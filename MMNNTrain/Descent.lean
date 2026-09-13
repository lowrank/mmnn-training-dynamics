import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
The deterministic first-hitting core of `MMNN_GD.tex`.

The paper numbers its post-entry iterates by `m = 1, 2, ...`.  This file
uses the shifted index `t = m - 1`, so `loss 0` is the entry loss `E`.
This isolates the proof of the contraction-to-hitting implication from the
model-specific calculation of the PL and Hessian estimates.
-/

namespace MMNNTrain

/-- `loss` obeys the scalar post-entry contraction used in the proof of
Theorem `thm: main`.  The intended rate is
`etaInfinity * n * mu / 2`. -/
structure OneStepDescent (loss : ℕ → ℝ) (rate : ℝ) : Prop where
  entry_nonneg : 0 ≤ loss 0
  rate_nonneg : 0 ≤ rate
  rate_le_one : rate ≤ 1
  step : ∀ t : ℕ, loss (t + 1) ≤ (1 - rate) * loss t

/-- The loss reaches `ε` at or before the post-entry time `N`. -/
def HitsBy (loss : ℕ → ℝ) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ t ≤ N, loss t ≤ ε

/-- `t` is the least time at which the loss is at most `ε`. -/
def IsFirstHit (loss : ℕ → ℝ) (ε : ℝ) (t : ℕ) : Prop :=
  loss t ≤ ε ∧ ∀ s < t, ε < loss s

/-- Repeated one-step contraction gives the corresponding power estimate. -/
theorem OneStepDescent.power_bound
    {loss : ℕ → ℝ} {rate : ℝ} (h : OneStepDescent loss rate) :
    ∀ t : ℕ, loss t ≤ (1 - rate) ^ t * loss 0 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      calc
        loss (t + 1) ≤ (1 - rate) * loss t := h.step t
        _ ≤ (1 - rate) * ((1 - rate) ^ t * loss 0) := by
          exact mul_le_mul_of_nonneg_left ih (by linarith [h.rate_le_one])
        _ = (1 - rate) ^ (t + 1) * loss 0 := by ring

/-- The elementary comparison used in the manuscript to pass from the
product contraction to the displayed exponential decay. -/
theorem one_sub_pow_le_exp_neg_mul
    {rate : ℝ} (hrate_le_one : rate ≤ 1) :
    ∀ t : ℕ, (1 - rate) ^ t ≤ Real.exp (-rate * (t : ℝ)) := by
  intro t
  calc
    (1 - rate) ^ t ≤ Real.exp (-rate) ^ t := by
      exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg rate) t
    _ = Real.exp ((t : ℝ) * -rate) := (Real.exp_nat_mul (-rate) t).symm
    _ = Real.exp (-rate * (t : ℝ)) := by
      congr 1
      exact mul_comm _ _

/-- The power estimate and `1 - rate ≤ exp (-rate)` give the paper's
post-entry exponential loss bound. -/
theorem OneStepDescent.exponential_bound
    {loss : ℕ → ℝ} {rate : ℝ} (h : OneStepDescent loss rate) (t : ℕ) :
    loss t ≤ Real.exp (-rate * (t : ℝ)) * loss 0 := by
  calc
    loss t ≤ (1 - rate) ^ t * loss 0 := h.power_bound t
    _ ≤ Real.exp (-rate * (t : ℝ)) * loss 0 := by
      exact mul_le_mul_of_nonneg_right
        (one_sub_pow_le_exp_neg_mul h.rate_le_one t)
        h.entry_nonneg

/-- The integer horizon in `eq: main explicit horizon`, after shifting to
post-entry time and writing `rate = etaInfinity * n * mu / 2`. -/
noncomputable def paperHorizon (E ε rate : ℝ) : ℕ :=
  ⌈(2 / rate) * Real.log (2 * E / ε)⌉₊

/-- The explicit horizon is long enough to overcome the logarithm of the
entry-to-target ratio.  This is a scalar fact; all standard analytic and
floor facts are imported from Mathlib. -/
theorem paperHorizon_log_bound
    {E ε rate : ℝ}
    (hE : 0 < E) (hε : 0 < ε) (hεE : ε < E) (hrate : 0 < rate) :
    Real.log (E / ε) ≤ rate * (paperHorizon E ε rate : ℝ) := by
  have hratio_pos : 0 < E / ε := div_pos hE hε
  have hratio_le : E / ε ≤ 2 * E / ε := by
    apply (div_le_div_iff_of_pos_right hε).2
    linarith
  have hlog_le : Real.log (E / ε) ≤ Real.log (2 * E / ε) :=
    Real.log_le_log hratio_pos hratio_le
  have hlarge_one : 1 ≤ 2 * E / ε := by
    apply (le_div_iff₀ hε).2
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (2 * E / ε) :=
    Real.log_nonneg hlarge_one
  have hceil : (2 / rate) * Real.log (2 * E / ε) ≤
      (paperHorizon E ε rate : ℝ) := by
    exact Nat.le_ceil _
  have hmult := mul_le_mul_of_nonneg_left hceil hrate.le
  have htwo : Real.log (2 * E / ε) ≤
      rate * ((2 / rate) * Real.log (2 * E / ε)) := by
    field_simp
    nlinarith
  exact hlog_le.trans (htwo.trans hmult)

/-- The scalar logarithmic-horizon calculation gives the terminal bound
needed by the descent theorem. -/
theorem paperHorizon_terminal_bound
    {E ε rate : ℝ}
    (hE : 0 < E) (hε : 0 < ε) (hεE : ε < E) (hrate : 0 < rate) :
    E * Real.exp (-rate * (paperHorizon E ε rate : ℝ)) ≤ ε := by
  have hratio_pos : 0 < E / ε := div_pos hE hε
  have hlog := paperHorizon_log_bound hE hε hεE hrate
  have hneg : -rate * (paperHorizon E ε rate : ℝ) ≤ -Real.log (E / ε) := by
    linarith
  have hexp : Real.exp (-rate * (paperHorizon E ε rate : ℝ)) ≤
      Real.exp (-Real.log (E / ε)) := (Real.exp_le_exp).2 hneg
  calc
    E * Real.exp (-rate * (paperHorizon E ε rate : ℝ)) ≤
        E * Real.exp (-Real.log (E / ε)) :=
      mul_le_mul_of_nonneg_left hexp hE.le
    _ = ε := by
      rw [Real.exp_neg, Real.exp_log hratio_pos]
      field_simp

/-- A certified terminal exponential bound forces a hit by that terminal
time.  This is the scalar conclusion of the stopping argument. -/
theorem hitsBy_of_exponential_terminal_bound
    {loss : ℕ → ℝ} {rate ε : ℝ} {N : ℕ}
    (hdescent : OneStepDescent loss rate)
    (hterminal : Real.exp (-rate * (N : ℝ)) * loss 0 ≤ ε) :
    HitsBy loss ε N := by
  refine ⟨N, le_rfl, ?_⟩
  exact (hdescent.exponential_bound N).trans hterminal

/-- The exact scalar horizon displayed in the manuscript yields a hit. -/
theorem hitsBy_paperHorizon
    {loss : ℕ → ℝ} {rate ε : ℝ}
    (hdescent : OneStepDescent loss rate)
    (hε : 0 < ε) (hεE : ε < loss 0) (hrate : 0 < rate) :
    HitsBy loss ε (paperHorizon (loss 0) ε rate) := by
  apply hitsBy_of_exponential_terminal_bound hdescent
  simpa [mul_comm] using paperHorizon_terminal_bound
    (lt_of_lt_of_le hε hεE.le) hε hεE hrate

/-- If a loss ever hits the target, its least hitting time exists and is a
literal first hit, not merely an existentially selected iterate. -/
theorem exists_firstHit
    {loss : ℕ → ℝ} {ε : ℝ}
    (h : ∃ t : ℕ, loss t ≤ ε) :
    ∃ t : ℕ, IsFirstHit loss ε t := by
  let p : ℕ → Prop := fun t => loss t ≤ ε
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro s hs
  exact lt_of_not_ge (Nat.find_min h hs)

/-- The first hit produced from a hit-by-time certificate is itself within
the same horizon. -/
theorem exists_firstHitBy
    {loss : ℕ → ℝ} {ε : ℝ} {N : ℕ}
    (h : HitsBy loss ε N) :
    ∃ t ≤ N, IsFirstHit loss ε t := by
  rcases h with ⟨u, huN, hu⟩
  let hExists : ∃ t : ℕ, loss t ≤ ε := ⟨u, hu⟩
  refine ⟨Nat.find hExists, ?_, Nat.find_spec hExists, ?_⟩
  · exact (Nat.find_min' hExists hu).trans huN
  · intro s hs
    exact lt_of_not_ge (Nat.find_min hExists hs)

end MMNNTrain
