import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
The centered one-dimensional Gaussian quadratic Laplace transform.

This is an exact scalar identity for Mathlib's `gaussianReal`; it contains no
conditional, product-space, or shell assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The zero-variance endpoint of the centered Gaussian quadratic Laplace
transform. -/
theorem integral_exp_neg_mul_sq_div_two_gaussianReal_zero_var (c : ℝ) :
    ∫ x, Real.exp (-(c * x ^ 2 / 2)) ∂gaussianReal 0 0 = 1 := by
  simp [gaussianReal_zero_var]

/-- A centered Gaussian of variance `v` has quadratic Laplace transform
`(1 + c v)^{-1/2}` for every nonnegative coefficient `c`. -/
theorem integral_exp_neg_mul_sq_div_two_gaussianReal_zero
    (c : ℝ) (hc : 0 ≤ c) (v : NNReal) :
    ∫ x, Real.exp (-(c * x ^ 2 / 2)) ∂gaussianReal 0 v =
      (Real.sqrt (1 + c * (v : ℝ)))⁻¹ := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var]
  have hv' : 0 < (v : ℝ) := by positivity
  have hcv : 0 ≤ c * (v : ℝ) := mul_nonneg hc NNReal.zero_le_coe
  have hone : 0 < 1 + c * (v : ℝ) := by linarith
  have hb : 0 < (1 + c * (v : ℝ)) / (2 * (v : ℝ)) := by positivity
  have hden : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hsqrt_den : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 hden).ne'
  have hsqrt_one : Real.sqrt (1 + c * (v : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 hone).ne'
  have hfrac : Real.pi / ((1 + c * (v : ℝ)) / (2 * (v : ℝ))) =
      (2 * Real.pi * (v : ℝ)) / (1 + c * (v : ℝ)) := by
    field_simp
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [gaussianPDFReal_def, smul_eq_mul, sub_zero]
  have hpoint (x : ℝ) :
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-x ^ 2 / (2 * (v : ℝ))) *
          Real.exp (-(c * x ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-((1 + c * (v : ℝ)) / (2 * (v : ℝ)) * x ^ 2)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  calc
    ∫ x, (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-x ^ 2 / (2 * (v : ℝ))) *
        Real.exp (-(c * x ^ 2 / 2)) =
      ∫ x, (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-((1 + c * (v : ℝ)) / (2 * (v : ℝ)) * x ^ 2)) := by
          apply integral_congr_ae
          filter_upwards with x
          exact hpoint x
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.sqrt (Real.pi / ((1 + c * (v : ℝ)) / (2 * (v : ℝ)))) := by
          rw [integral_const_mul]
          congr 1
          convert integral_gaussian ((1 + c * (v : ℝ)) / (2 * (v : ℝ))) using 1
          all_goals ring_nf
    _ = (Real.sqrt (1 + c * (v : ℝ)))⁻¹ := by
      rw [hfrac, Real.sqrt_div (le_of_lt hden)]
      field_simp

/-- A centered Gaussian of variance `v` has positive quadratic Laplace transform
`(1 - c v)^{-1/2}` below its exact integrability threshold. -/
theorem integral_exp_mul_sq_div_two_gaussianReal_zero
    (c : ℝ) (hc : 0 ≤ c) (v : NNReal) (hcv : c * (v : ℝ) < 1) :
    ∫ x, Real.exp (c * x ^ 2 / 2) ∂gaussianReal 0 v =
      (Real.sqrt (1 - c * (v : ℝ)))⁻¹ := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var]
  have hv' : 0 < (v : ℝ) := by positivity
  have hcv_nonneg : 0 ≤ c * (v : ℝ) := mul_nonneg hc NNReal.zero_le_coe
  have hone : 0 < 1 - c * (v : ℝ) := sub_pos.mpr hcv
  have hb : 0 < (1 - c * (v : ℝ)) / (2 * (v : ℝ)) := by positivity
  have hden : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hsqrt_den : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 hden).ne'
  have hsqrt_one : Real.sqrt (1 - c * (v : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 hone).ne'
  have hfrac : Real.pi / ((1 - c * (v : ℝ)) / (2 * (v : ℝ))) =
      (2 * Real.pi * (v : ℝ)) / (1 - c * (v : ℝ)) := by
    field_simp
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [gaussianPDFReal_def, smul_eq_mul, sub_zero]
  have hpoint (x : ℝ) :
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-x ^ 2 / (2 * (v : ℝ))) *
          Real.exp (c * x ^ 2 / 2) =
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-((1 - c * (v : ℝ)) / (2 * (v : ℝ)) * x ^ 2)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  calc
    ∫ x, (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-x ^ 2 / (2 * (v : ℝ))) *
        Real.exp (c * x ^ 2 / 2) =
      ∫ x, (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-((1 - c * (v : ℝ)) / (2 * (v : ℝ)) * x ^ 2)) := by
          apply integral_congr_ae
          filter_upwards with x
          exact hpoint x
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.sqrt (Real.pi / ((1 - c * (v : ℝ)) / (2 * (v : ℝ)))) := by
          rw [integral_const_mul]
          congr 1
          convert integral_gaussian ((1 - c * (v : ℝ)) / (2 * (v : ℝ))) using 1
          all_goals ring_nf
    _ = (Real.sqrt (1 - c * (v : ℝ)))⁻¹ := by
      rw [hfrac, Real.sqrt_div (le_of_lt hden)]
      field_simp

/-- The positive quadratic Gaussian Laplace integrand is integrable exactly
below the same threshold used by its closed form. -/
theorem integrable_exp_mul_sq_div_two_gaussianReal_zero
    (c : ℝ) (_hc : 0 ≤ c) (v : NNReal) (hcv : c * (v : ℝ) < 1) :
    Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2 / 2)) (gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var]
    apply integrable_dirac
    finiteness
  have hv' : 0 < (v : ℝ) := by positivity
  have hone : 0 < 1 - c * (v : ℝ) := sub_pos.mpr hcv
  have hb : 0 < (1 - c * (v : ℝ)) / (2 * (v : ℝ)) := by positivity
  rw [gaussianReal_of_var_ne_zero _ hv]
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 v)
    (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
  have hpoint :
      (fun x : ℝ ↦ (gaussianPDF 0 v x).toReal • Real.exp (c * x ^ 2 / 2)) =
        fun x ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-((1 - c * (v : ℝ)) / (2 * (v : ℝ)) * x ^ 2)) := by
    funext x
    rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hpoint]
  simpa only [neg_mul] using
    (integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹

end

end MMNNTrain
