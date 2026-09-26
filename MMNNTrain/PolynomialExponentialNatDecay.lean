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

/-- A fixed polynomial times a positive exponential decay is eventually
smaller than every prescribed inverse natural power. -/
theorem eventually_natCast_pow_mul_exp_neg_mul_lt_inv_pow
    (K c : ℝ) (k m : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ) ^ k * Real.exp (-(c * (n : ℝ)))) < ((n : ℝ) ^ m)⁻¹ := by
  have hdecay : Tendsto (fun n : ℕ ↦
      K * ((n : ℝ) ^ (k + m) * Real.exp (-(c * (n : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul
        (tendsto_natCast_pow_mul_exp_neg_mul_atTop_nhds_zero (k + m) hc))
  have hsmall : ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ) ^ (k + m) * Real.exp (-(c * (n : ℝ)))) < 1 :=
    hdecay.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall] with n hn hsmall
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hproduct :
      (K * ((n : ℝ) ^ k * Real.exp (-(c * (n : ℝ))))) * (n : ℝ) ^ m < 1 := by
    calc
      _ = K * ((n : ℝ) ^ (k + m) * Real.exp (-(c * (n : ℝ)))) := by
        rw [pow_add]
        ring
      _ < 1 := hsmall
  rw [inv_eq_one_div]
  exact (lt_div_iff₀ (pow_pos hnReal m)).2 hproduct

end

end MMNNTrain
