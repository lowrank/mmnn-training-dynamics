import MMNNTrain.Dynamics.Schedules.ScheduleParameters
import Mathlib.Tactic

/-!
Finite scalar consequences of the manuscript's post-entry learning rate.
The genuinely asymptotic input is isolated as a lower bound on `log n`;
all width cancellation and rate bookkeeping below are exact.
-/

namespace MMNNTrain

open Filter Topology

/-! The manuscript sets `q = (log n)^(-Q)`, `Lambda = (log n)^lambda`,
and `mu = q / Lambda`.  The definitions below keep that normalization
visible instead of leaving the eventual `mu <= 1/4` condition as an
unrelated scalar premise. -/

/-- The literal logarithmic ridge scale `q / Lambda` from the manuscript. -/
noncomputable def manuscriptRidgeScale (n : ℕ) (Q lambda : ℝ) : ℝ :=
  (Real.log (n : ℝ)) ^ (-Q) / (Real.log (n : ℝ)) ^ lambda

/-- On the positive-log region, the displayed quotient is one inverse
logarithmic power with exponent `Q + lambda`. -/
theorem manuscriptRidgeScale_eq_inverseLogPower
    {n : ℕ} {Q lambda : ℝ} (hlog : 0 < Real.log (n : ℝ)) :
    manuscriptRidgeScale n Q lambda =
      (Real.log (n : ℝ)) ^ (-(Q + lambda)) := by
  unfold manuscriptRidgeScale
  rw [← Real.rpow_sub hlog (-Q) lambda]
  congr 1
  ring

/-- The manuscript ridge scale tends to zero whenever `Q + lambda` is
positive. -/
theorem tendsto_manuscriptRidgeScale_zero
    {Q lambda : ℝ} (hQlambda : 0 < Q + lambda) :
    Tendsto (fun n : ℕ ↦ manuscriptRidgeScale n Q lambda) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (-(Q + lambda))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hQlambda
  have hcomp := hpow.comp hlog
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  simpa only [Function.comp_apply] using
    (manuscriptRidgeScale_eq_inverseLogPower (Q := Q) (lambda := lambda)
      (Real.log_pos (by exact_mod_cast hn))).symm

/-- Above a finite width threshold, the literal manuscript ridge scale
satisfies the positivity and quarter-size hypotheses needed by the finite
post-entry rate ledger. -/
theorem eventually_manuscriptRidgeScale_nonneg_le_quarter
    {Q lambda : ℝ} (hQlambda : 0 < Q + lambda) :
    ∀ᶠ n : ℕ in atTop,
      1 < n ∧ 1 ≤ Real.log (n : ℝ) ∧
        0 ≤ manuscriptRidgeScale n Q lambda ∧
        manuscriptRidgeScale n Q lambda ≤ 1 / 4 := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmu : ∀ᶠ n : ℕ in atTop,
      manuscriptRidgeScale n Q lambda ≤ 1 / 4 :=
    (tendsto_manuscriptRidgeScale_zero hQlambda).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hlog.eventually (eventually_ge_atTop (1 : ℝ)), hmu] with n hn hlog hmu
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog
  have hmu_pos : 0 ≤ manuscriptRidgeScale n Q lambda := by
    unfold manuscriptRidgeScale
    positivity
  exact ⟨hn, hlog, hmu_pos, hmu⟩

/-- Multiplying the post-entry rate by width leaves only the inverse
logarithmic factor. -/
theorem etaInfinity_mul_width_eq_inv_logRpow
    {n : ℕ} (stepExponent : ℝ) (hn : n ≠ 0) (hlog : 0 < Real.log (n : ℝ)) :
    etaInfinity n stepExponent * (n : ℝ) =
      ((Real.log (n : ℝ)) ^ stepExponent)⁻¹ := by
  unfold etaInfinity
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hlogPow : (Real.log (n : ℝ)) ^ stepExponent ≠ 0 :=
    (Real.rpow_pos_of_pos hlog stepExponent).ne'
  field_simp [hnReal, hlogPow]

/-- Above the logarithmic threshold one, the width-scaled post-entry rate is
at most one. -/
theorem etaInfinity_mul_width_le_one
    {n : ℕ} {stepExponent : ℝ} (hn : 0 < n)
    (hlog : 1 ≤ Real.log (n : ℝ)) (hstepExponent : 0 ≤ stepExponent) :
    etaInfinity n stepExponent * (n : ℝ) ≤ 1 := by
  rw [etaInfinity_mul_width_eq_inv_logRpow stepExponent (Nat.ne_of_gt hn)
    (lt_of_lt_of_le zero_lt_one hlog)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog hstepExponent)

/-- A PL coefficient no larger than twice the width automatically satisfies
the post-entry rate condition used by the finite hitting certificate. -/
theorem etaInfinity_mul_nmu_div_two_le_one_of_nmu_le_two_width
    {n : ℕ} {stepExponent nmu : ℝ} (hn : 0 < n)
    (hlog : 1 ≤ Real.log (n : ℝ)) (hstepExponent : 0 ≤ stepExponent)
    (hnmu : nmu ≤ 2 * (n : ℝ)) :
    etaInfinity n stepExponent * nmu / 2 ≤ 1 := by
  have hscale := etaInfinity_mul_width_le_one hn hlog hstepExponent
  have heta : 0 ≤ etaInfinity n stepExponent := by
    unfold etaInfinity
    positivity
  calc
    etaInfinity n stepExponent * nmu / 2 = (etaInfinity n stepExponent / 2) * nmu := by
      ring
    _ ≤ (etaInfinity n stepExponent / 2) * (2 * (n : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hnmu (div_nonneg heta (by norm_num))
    _ = etaInfinity n stepExponent * (n : ℝ) := by ring
    _ ≤ 1 := hscale

/-- If a spectral threshold is at most one quarter, its width-scaled
post-entry rate meets the manuscript's `n etaInfinity mu <= 1 / 4` condition. -/
theorem etaInfinity_mul_width_mu_le_quarter
    {n : ℕ} {stepExponent mu : ℝ} (hn : 0 < n)
    (hlog : 1 ≤ Real.log (n : ℝ)) (hstepExponent : 0 ≤ stepExponent)
    (hmu : 0 ≤ mu) (hmuQuarter : mu ≤ 1 / 4) :
    etaInfinity n stepExponent * (n : ℝ) * mu ≤ 1 / 4 := by
  have hscale := etaInfinity_mul_width_le_one hn hlog hstepExponent
  calc
    etaInfinity n stepExponent * (n : ℝ) * mu ≤ 1 * mu := by
      exact mul_le_mul_of_nonneg_right hscale hmu
    _ = mu := by ring
    _ ≤ 1 / 4 := hmuQuarter

/-/ The manuscript's spectral normalization supplies both finite-horizon rate
conditions at once when the PL scale is `n * mu`. -/
theorem etaInfinity_mul_width_mu_schedule_bounds
    {n : ℕ} {stepExponent mu : ℝ} (hn : 0 < n)
    (hlog : 1 ≤ Real.log (n : ℝ)) (hstepExponent : 0 ≤ stepExponent)
    (hmu : 0 ≤ mu) (hmuQuarter : mu ≤ 1 / 4) :
    etaInfinity n stepExponent * ((n : ℝ) * mu) ≤ 1 / 4 ∧
      etaInfinity n stepExponent * ((n : ℝ) * mu) / 2 ≤ 1 := by
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using
      etaInfinity_mul_width_mu_le_quarter hn hlog hstepExponent hmu hmuQuarter
  · have hquarter := etaInfinity_mul_width_mu_le_quarter
      hn hlog hstepExponent hmu hmuQuarter
    nlinarith

/-- The concrete manuscript normalization discharges both finite-horizon
post-entry rate inequalities eventually, once the selected logarithmic
exponents give `Q + lambda > 0`. -/
theorem eventually_manuscriptRidgeScale_schedule_bounds
    {Q lambda stepExponent : ℝ} (hQlambda : 0 < Q + lambda)
    (hstepExponent : 0 ≤ stepExponent) :
    ∀ᶠ n : ℕ in atTop,
      1 < n ∧
        etaInfinity n stepExponent *
            ((n : ℝ) * manuscriptRidgeScale n Q lambda) ≤ 1 / 4 ∧
        etaInfinity n stepExponent *
            ((n : ℝ) * manuscriptRidgeScale n Q lambda) / 2 ≤ 1 := by
  filter_upwards [eventually_manuscriptRidgeScale_nonneg_le_quarter hQlambda] with n h
  rcases h with ⟨hn, hlog, hmu, hmuQuarter⟩
  have hbounds := etaInfinity_mul_width_mu_schedule_bounds
    (n := n) (stepExponent := stepExponent)
    (mu := manuscriptRidgeScale n Q lambda)
    (by exact Nat.zero_lt_of_lt hn) hlog hstepExponent hmu hmuQuarter
  exact ⟨hn, hbounds.1, hbounds.2⟩

end MMNNTrain
