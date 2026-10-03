import MMNNTrain.Dynamics.Schedules.Schedule
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
## Mathematical correspondence

Role: Schedule-definition scaffold.
Mathematical content: Defines the first-kick and late rates and proves the scheduled post-entry
learning-rate comparisons.
Lean entry: `etaKick`, `etaInfinity`.
Manuscript references (secondary): `eq: hyperparameters introduction`, `eq: learning rate
introduction`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
Concrete scalar parameters from `eq: hyperparameters introduction` and
`eq: learning rate introduction` of `MMNN_GD.tex`.

The asymptotic comparison `etaInfinity < etaKick` is intentionally an
analytic large-width obligation.  This module records the exact formulas and
then reuses the generic schedule lemmas once that comparison is available.
-/

namespace MMNNTrain

open Filter Topology

/-- The first-update rate `sqrt r * Lambda / n`. -/
noncomputable def etaKick (n r : ℕ) (expansion : ℝ) : ℝ :=
  Real.sqrt (r : ℝ) * expansion / n

/-- Multiplying the manuscript's first-kick rate by a nonzero width cancels
the displayed denominator exactly. -/
theorem width_mul_etaKick {n r : ℕ} (expansion : ℝ) (hn : n ≠ 0) :
    (n : ℝ) * etaKick n r expansion = Real.sqrt (r : ℝ) * expansion := by
  unfold etaKick
  have hnReal : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  field_simp [hnReal]

/-- The post-entry limiting rate `1 / (n (log n)^M_eta)`. -/
noncomputable def etaInfinity (n : ℕ) (stepExponent : ℝ) : ℝ :=
  1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ stepExponent)

/-- The geometric interpolation ratio `gamma_lr = etaInfinity / etaKick`. -/
noncomputable def gammaLR (n r : ℕ) (expansion stepExponent : ℝ) : ℝ :=
  etaInfinity n stepExponent / etaKick n r expansion

/-- The concrete parameters reproduce the generic schedule definition. -/
theorem learningRate_eq_scheduleParameters
    (n r : ℕ) (expansion stepExponent : ℝ) (m : ℕ) :
    learningRate (etaKick n r expansion) (etaInfinity n stepExponent) m =
      etaInfinity n stepExponent +
        (etaKick n r expansion - etaInfinity n stepExponent) *
          (gammaLR n r expansion stepExponent) ^ m := by
  rfl

/-- The first scheduled update is precisely the manuscript's kick rate. -/
theorem learningRate_zero_eq_etaKick
    (n r : ℕ) (expansion stepExponent : ℝ) :
    learningRate (etaKick n r expansion) (etaInfinity n stepExponent) 0 =
      etaKick n r expansion :=
  learningRate_zero _ _

/-- The kick rate is positive when width, rank, and expansion are positive. -/
theorem etaKick_pos {n r : ℕ} {expansion : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hexpansion : 0 < expansion) :
    0 < etaKick n r expansion := by
  unfold etaKick
  exact div_pos
    (mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hr)) hexpansion)
    (by exact_mod_cast hn)

/-- The limiting rate is positive for every width above one. -/
theorem etaInfinity_pos {n : ℕ} {stepExponent : ℝ} (hn : 1 < n) :
    0 < etaInfinity n stepExponent := by
  unfold etaInfinity
  apply one_div_pos.mpr
  refine mul_pos (by exact_mod_cast (Nat.zero_lt_of_lt hn)) ?_
  exact Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn)) _

/-- The explicit logarithmic post-entry rate is eventually smaller than the
manuscript's positive first-kick rate.  This discharges the schedule
comparison from the displayed formulas for fixed positive rank, expansion,
and step exponent; later analytic modules may still impose a concrete finite
width threshold. -/
theorem eventually_etaInfinity_lt_etaKick
    {r : ℕ} {expansion stepExponent : ℝ}
    (hr : 0 < r) (hexpansion : 0 < expansion)
    (hstepExponent : 0 < stepExponent) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 < n ∧ 0 < etaInfinity n stepExponent ∧
        etaInfinity n stepExponent < etaKick n r expansion := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ stepExponent)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hstepExponent).comp hlog
  have hpowInv : Tendsto (fun n : ℕ => ((Real.log (n : ℝ)) ^ stepExponent)⁻¹)
      Filter.atTop (𝓝 0) := hpow.inv_tendsto_atTop
  have hconstant : 0 < Real.sqrt (r : ℝ) * expansion := by
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hr)) hexpansion
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      ((Real.log (n : ℝ)) ^ stepExponent)⁻¹ < Real.sqrt (r : ℝ) * expansion :=
    hpowInv.eventually (Iio_mem_nhds hconstant)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℕ)] with n hsmall hn
  refine ⟨hn, etaInfinity_pos hn, ?_⟩
  unfold etaInfinity etaKick
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hn)
  have hpowpos : 0 < (Real.log (n : ℝ)) ^ stepExponent :=
    Real.rpow_pos_of_pos hlogpos _
  have hrewrite :
      1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ stepExponent) =
        (1 / (Real.log (n : ℝ)) ^ stepExponent) / (n : ℝ) := by
    field_simp [ne_of_gt hnreal, ne_of_gt hpowpos]
  rw [hrewrite]
  apply (div_lt_div_iff_of_pos_right hnreal).2
  simpa only [one_div] using hsmall

/-- The interpolation ratio is positive under the concrete positivity
conditions. -/
theorem gammaLR_pos {n r : ℕ} {expansion stepExponent : ℝ}
    (hn : 1 < n) (hr : 0 < r) (hexpansion : 0 < expansion) :
    0 < gammaLR n r expansion stepExponent := by
  unfold gammaLR
  exact div_pos (etaInfinity_pos hn)
    (etaKick_pos (Nat.zero_lt_of_lt hn) hr hexpansion)

/-- The concrete schedule inherits the manuscript's post-entry rate sandwich
eventually, with no separately supplied comparison hypothesis. -/
theorem eventually_learningRate_postEntry_bounds_parameters
    {r : ℕ} {expansion stepExponent : ℝ}
    (hr : 0 < r) (hexpansion : 0 < expansion)
    (hstepExponent : 0 < stepExponent) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, 1 ≤ m →
        etaInfinity n stepExponent <
            learningRate (etaKick n r expansion) (etaInfinity n stepExponent) m ∧
          learningRate (etaKick n r expansion) (etaInfinity n stepExponent) m <
            2 * etaInfinity n stepExponent := by
  filter_upwards [eventually_etaInfinity_lt_etaKick hr hexpansion hstepExponent] with n hn
  rcases hn with ⟨hn, hInfinity, hKick⟩
  intro m hm
  exact learningRate_postEntry_bounds hm (etaInfinity_pos hn) hKick

/-- Once the large-width comparison between the two concrete rates has been
established, the interpolation factor is strictly below one. -/
theorem gammaLR_lt_one {n r : ℕ} {expansion stepExponent : ℝ}
    (hn : 1 < n)
    (hInfinity : etaInfinity n stepExponent < etaKick n r expansion) :
    gammaLR n r expansion stepExponent < 1 := by
  unfold gammaLR
  exact (div_lt_one₀ (lt_trans (etaInfinity_pos hn) hInfinity)).2 hInfinity

/-- The manuscript's post-entry rate sandwich for the concrete parameters.
The only non-algebraic input is the eventual comparison of the displayed
parameter formulas. -/
theorem learningRate_postEntry_bounds_parameters
    {n r m : ℕ} {expansion stepExponent : ℝ}
    (hm : 1 ≤ m) (hn : 1 < n)
    (hInfinity : etaInfinity n stepExponent < etaKick n r expansion) :
    etaInfinity n stepExponent <
      learningRate (etaKick n r expansion) (etaInfinity n stepExponent) m ∧
      learningRate (etaKick n r expansion) (etaInfinity n stepExponent) m <
        2 * etaInfinity n stepExponent :=
  learningRate_postEntry_bounds hm (etaInfinity_pos hn) hInfinity

end MMNNTrain
