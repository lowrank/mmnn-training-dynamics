import MMNNTrain.GaussianQuadraticLaplace
import MMNNTrain.InitializationAmplitudeStandardization
import Mathlib.Probability.Independence.Integration

/-!
The exact quadratic Laplace transform of the standardized output-amplitude block.

This is the product identity underlying the weighted covariance step in the
compressed-surrogate argument.  It does not itself give a concentration bound:
that still requires a Chernoff optimization and the finite-feature approximation.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- Nonnegative weighted squares of the independent standardized output amplitudes have their
exact product Laplace transform. -/
theorem initialization_standardizedOutputAmplitude_integral_exp_neg_weighted_sq_sum_div_two
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hweight : ∀ k, 0 ≤ weight k) :
    ∫ z, Real.exp (-∑ k, c * weight k *
      initializationStandardizedOutputAmplitudeVector n r z k ^ 2 / 2)
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      ∏ k, (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  change ∫ z, Real.exp (-∑ k, c * weight k * (X k z) ^ 2 / 2) ∂μ = _
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_iIndepFun n r
  have hXmeas (k : Fin n) : Measurable (X k) := by
    simpa [X, Function.comp_def, initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector] using
      (continuous_const_mul (Real.sqrt (n : ℝ))).measurable.comp
        (measurable_pi_apply (.outputAmplitude k : InitializationCoordinate n r))
  have hmeas (k : Fin n) : AEStronglyMeasurable
      (fun z ↦ Real.exp (-(c * weight k * (X k z) ^ 2 / 2))) μ := by
    apply Measurable.aestronglyMeasurable
    have hcontinuous : Continuous (fun x : ℝ ↦ Real.exp (-(c * weight k * x ^ 2 / 2))) := by
      fun_prop
    exact hcontinuous.measurable.comp (hXmeas k)
  have hY : iIndepFun (fun k z ↦ Real.exp (-(c * weight k * (X k z) ^ 2 / 2))) μ :=
    hX.comp (fun k x ↦ Real.exp (-(c * weight k * x ^ 2 / 2))) (fun _ ↦ by fun_prop)
  calc
    ∫ z, Real.exp (-∑ k, c * weight k * (X k z) ^ 2 / 2) ∂μ =
        ∫ z, ∏ k, Real.exp (-(c * weight k * (X k z) ^ 2 / 2)) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ = ∏ k, ∫ z, Real.exp (-(c * weight k * (X k z) ^ 2 / 2)) ∂μ :=
      hY.integral_fun_prod_eq_prod_integral hmeas
    _ = ∏ k, (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹ := by
      apply Finset.prod_congr rfl
      intro k _
      have hlaw := initialization_standardizedOutputAmplitude_hasLaw n r hn k
      have htransform : AEStronglyMeasurable
          (fun x ↦ Real.exp (-(c * weight k * x ^ 2 / 2)))
          (gaussianReal 0 (1 / 3 : NNReal)) := by
        fun_prop
      calc
        ∫ z, Real.exp (-(c * weight k * (X k z) ^ 2 / 2)) ∂μ =
            ∫ x, Real.exp (-(c * weight k * x ^ 2 / 2)) ∂gaussianReal 0 (1 / 3 : NNReal) := by
          simpa only [X, μ, Function.comp_apply] using hlaw.integral_comp htransform
        _ = (Real.sqrt (1 + (c * weight k) * ((1 / 3 : NNReal) : ℝ)))⁻¹ :=
          integral_exp_neg_mul_sq_div_two_gaussianReal_zero (c * weight k)
            (mul_nonneg hc (hweight k)) (1 / 3 : NNReal)
        _ = (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹ := by norm_num

end

end MMNNTrain
