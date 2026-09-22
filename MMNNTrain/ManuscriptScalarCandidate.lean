import MMNNTrain.ScheduleParameters
import Mathlib.Tactic

/-!
Finite scalar consequences of the manuscript's post-entry learning rate.
The genuinely asymptotic input is isolated as a lower bound on `log n`;
all width cancellation and rate bookkeeping below are exact.
-/

namespace MMNNTrain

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

end MMNNTrain
