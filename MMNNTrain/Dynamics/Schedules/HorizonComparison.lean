import MMNNTrain.Dynamics.Descent.Descent
import MMNNTrain.Dynamics.Schedules.ExponentLedger
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
The final scalar comparison between the explicit ceiling in `paperHorizon`
and the manuscript's power-of-log iteration budget.

The analytic estimate which absorbs `log log n` into the positive slack is
kept as a hypothesis.  The lemmas here perform only the exact ceiling and
index-shift bookkeeping needed to consume that estimate.
-/

namespace MMNNTrain

/-- The integer interpretation of the manuscript's `(log n)^M` horizon. -/
noncomputable def logarithmicHorizon (n : ℕ) (timeExponent : ℝ) : ℕ :=
  ⌊(Real.log (n : ℝ)) ^ timeExponent⌋₊

/-- A real lower bound by one gives the corresponding nontrivial natural
logarithmic horizon. -/
theorem one_le_logarithmicHorizon {n : ℕ} {timeExponent : ℝ}
    (horizonNontrivial : 1 ≤ (Real.log (n : ℝ)) ^ timeExponent) :
    1 ≤ logarithmicHorizon n timeExponent := by
  unfold logarithmicHorizon
  apply Nat.le_floor
  simpa using horizonNontrivial

/-- A scalar envelope with one extra unit absorbs the ceiling in
`paperHorizon`.  The natural `offset` also accounts for the manuscript's
post-entry index shift: use `offset = 1` to bound the source iterate `N + 1`.
-/
theorem paperHorizon_add_le_logarithmicHorizon
    {E ε rate timeExponent : ℝ} {n offset : ℕ}
    (hsource_nonneg : 0 ≤ (2 / rate) * Real.log (2 * E / ε))
    (hbudget : (2 / rate) * Real.log (2 * E / ε) + (offset : ℝ) + 1 ≤
      (Real.log (n : ℝ)) ^ timeExponent) :
    paperHorizon E ε rate + offset ≤ logarithmicHorizon n timeExponent := by
  apply Nat.le_floor
  have hceil : (paperHorizon E ε rate : ℝ) <
      (2 / rate) * Real.log (2 * E / ε) + 1 := by
    exact Nat.ceil_lt_add_one hsource_nonneg
  have hshift := add_lt_add_right hceil (offset : ℝ)
  have hcast : ((paperHorizon E ε rate + offset : ℕ) : ℝ) <
      (2 / rate) * Real.log (2 * E / ε) + 1 + offset := by
    simpa [Nat.cast_add, add_assoc, add_left_comm, add_comm] using hshift
  exact hcast.le.trans (by simpa [add_assoc, add_left_comm, add_comm] using hbudget)

/-- Positivity of the entry loss, target, and rate supplies the nonnegative
source term required by the ceiling bookkeeping lemma. -/
theorem paperHorizon_add_le_logarithmicHorizon_of_pos
    {E ε rate timeExponent : ℝ} {n offset : ℕ}
    (hε : 0 < ε) (hεE : ε < E) (hrate : 0 < rate)
    (hbudget : (2 / rate) * Real.log (2 * E / ε) + (offset : ℝ) + 1 ≤
      (Real.log (n : ℝ)) ^ timeExponent) :
    paperHorizon E ε rate + offset ≤ logarithmicHorizon n timeExponent := by
  apply paperHorizon_add_le_logarithmicHorizon (offset := offset)
  · apply mul_nonneg
    · exact (div_pos (by norm_num) hrate).le
    · apply Real.log_nonneg
      apply (le_div_iff₀ hε).2
      linarith
  · exact hbudget

/-- The zero-offset form bounds the post-entry horizon `N` itself. -/
theorem paperHorizon_le_logarithmicHorizon_of_pos
    {E ε rate timeExponent : ℝ} {n : ℕ}
    (hε : 0 < ε) (hεE : ε < E) (hrate : 0 < rate)
    (hbudget : (2 / rate) * Real.log (2 * E / ε) + 1 ≤
      (Real.log (n : ℝ)) ^ timeExponent) :
    paperHorizon E ε rate ≤ logarithmicHorizon n timeExponent := by
  simpa using paperHorizon_add_le_logarithmicHorizon_of_pos
    (n := n) (offset := 0) hε hεE hrate (by simpa using hbudget)

/-- The source-iterate form of the comparison, with the selected `M_T` from
the exponent ledger.  Its explicit budget is the sole remaining large-width
scalar estimate required for this step of the headline theorem. -/
theorem paperHorizon_succ_le_selectedLogarithmicHorizon
    {E ε rate Kanc Q lambda deltaExp : ℝ} {n : ℕ}
    (hε : 0 < ε) (hεE : ε < E) (hrate : 0 < rate)
    (hbudget : (2 / rate) * Real.log (2 * E / ε) + 2 ≤
      (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp) :
    paperHorizon E ε rate + 1 ≤
      logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp) := by
  apply paperHorizon_add_le_logarithmicHorizon_of_pos
    (n := n) (offset := 1) hε hεE hrate
  linarith

end MMNNTrain
