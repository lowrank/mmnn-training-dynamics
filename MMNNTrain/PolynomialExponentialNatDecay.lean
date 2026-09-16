import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Polynomial factors times a strictly decaying exponential along natural widths.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- A fixed polynomial in a natural parameter is dominated by any positive
exponential decay rate. -/
theorem tendsto_natCast_pow_mul_exp_neg_mul_atTop_nhds_zero
    (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-(a * (n : ℝ)))) atTop (𝓝 0) := by
  have hlinear : Tendsto (fun n : ℕ ↦ a * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hbase : Tendsto (fun n : ℕ ↦
      (a * (n : ℝ)) ^ k * Real.exp (-(a * (n : ℝ)))) atTop (𝓝 0) := by
    exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k |>.comp hlinear).congr'
      (Filter.Eventually.of_forall fun n ↦ rfl)
  have hscaled : Tendsto (fun n : ℕ ↦ (a ^ k)⁻¹ *
      ((a * (n : ℝ)) ^ k * Real.exp (-(a * (n : ℝ))))) atTop (𝓝 ((a ^ k)⁻¹ * 0)) :=
    tendsto_const_nhds.mul hbase
  have heq : (fun n : ℕ ↦ (a ^ k)⁻¹ *
      ((a * (n : ℝ)) ^ k * Real.exp (-(a * (n : ℝ))))) =ᶠ[atTop]
      fun n ↦ (n : ℝ) ^ k * Real.exp (-(a * (n : ℝ))) := by
    filter_upwards with n
    rw [mul_pow]
    field_simp [ha.ne']
  simpa only [mul_zero] using hscaled.congr' heq

end

end MMNNTrain
