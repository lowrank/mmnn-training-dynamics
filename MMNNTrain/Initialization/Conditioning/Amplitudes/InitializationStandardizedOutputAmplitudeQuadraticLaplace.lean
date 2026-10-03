import MMNNTrain.Scaffold.Probability.Gaussian.GaussianQuadraticLaplace
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeStandardization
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

/-- Below the coordinatewise variance thresholds, the positive quadratic
Laplace transform of independent standardized output amplitudes factors into
the exact finite Gaussian product. -/
theorem initialization_standardizedOutputAmplitude_integral_exp_weighted_sq_sum_div_two
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hweight : ∀ k, 0 ≤ weight k)
    (hcv : ∀ k, c * weight k * (1 / 3 : ℝ) < 1) :
    ∫ z, Real.exp (c * ∑ k, weight k *
      initializationStandardizedOutputAmplitudeVector n r z k ^ 2 / 2)
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  change ∫ z, Real.exp (c * ∑ k, weight k * (X k z) ^ 2 / 2) ∂μ = _
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_iIndepFun n r
  have hmeas (k : Fin n) : AEStronglyMeasurable
      (fun z ↦ Real.exp (c * weight k * (X k z) ^ 2 / 2)) μ := by
    apply Measurable.aestronglyMeasurable
    have hcoordinate : Measurable (X k) := by
      simpa [X, Function.comp_def, initializationStandardizedOutputAmplitudeVector,
        initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector] using
      (continuous_const_mul (Real.sqrt (n : ℝ))).measurable.comp
          (measurable_pi_apply (.outputAmplitude k : InitializationCoordinate n r))
    have hcontinuous : Continuous (fun x : ℝ ↦
        Real.exp (c * weight k * x ^ 2 / 2)) := by
      fun_prop
    exact hcontinuous.measurable.comp hcoordinate
  have hY : iIndepFun (fun k z ↦ Real.exp (c * weight k * (X k z) ^ 2 / 2)) μ :=
    hX.comp (fun k x ↦ Real.exp (c * weight k * x ^ 2 / 2)) (fun _ ↦ by fun_prop)
  calc
    ∫ z, Real.exp (c * ∑ k, weight k * (X k z) ^ 2 / 2) ∂μ =
        ∫ z, ∏ k, Real.exp (c * weight k * (X k z) ^ 2 / 2) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = ∏ k, ∫ z, Real.exp (c * weight k * (X k z) ^ 2 / 2) ∂μ :=
      hY.integral_fun_prod_eq_prod_integral hmeas
    _ = ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
      apply Finset.prod_congr rfl
      intro k _
      have hlaw := initialization_standardizedOutputAmplitude_hasLaw n r hn k
      have htransform : AEStronglyMeasurable
          (fun x ↦ Real.exp (c * weight k * x ^ 2 / 2))
          (gaussianReal 0 (1 / 3 : NNReal)) := by
        fun_prop
      calc
        ∫ z, Real.exp (c * weight k * (X k z) ^ 2 / 2) ∂μ =
            ∫ x, Real.exp (c * weight k * x ^ 2 / 2)
              ∂gaussianReal 0 (1 / 3 : NNReal) := by
                simpa only [X, μ, Function.comp_apply] using hlaw.integral_comp htransform
        _ = (Real.sqrt (1 - (c * weight k) * ((1 / 3 : NNReal) : ℝ)))⁻¹ :=
          integral_exp_mul_sq_div_two_gaussianReal_zero (c * weight k)
            (mul_nonneg hc (hweight k)) (1 / 3 : NNReal) (by
              have h := hcv k
              norm_num at h ⊢
              exact h)
        _ = (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
          norm_num

/-- The positive quadratic Laplace integrand of standardized output
amplitudes is integrable under the same coordinatewise threshold. -/
theorem initialization_standardizedOutputAmplitude_integrable_exp_weighted_sq_sum_div_two
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hweight : ∀ k, 0 ≤ weight k)
    (hcv : ∀ k, c * weight k * (1 / 3 : ℝ) < 1) :
    Integrable (fun z ↦ Real.exp (c * ∑ k, weight k *
      initializationStandardizedOutputAmplitudeVector n r z k ^ 2 / 2))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  let Q : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ weight k * (X k z) ^ 2 / 2
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_iIndepFun n r
  have hXmeas (k : Fin n) : Measurable (X k) := by
    simpa [X, Function.comp_def, initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector] using
      (continuous_const_mul (Real.sqrt (n : ℝ))).measurable.comp
        (measurable_pi_apply (.outputAmplitude k : InitializationCoordinate n r))
  have hQ : iIndepFun Q μ :=
    hX.comp (fun k x ↦ weight k * x ^ 2 / 2) (fun _ ↦ by fun_prop)
  have hQmeas (k : Fin n) : Measurable (Q k) := by
    dsimp only [Q]
    exact measurable_const.mul ((hXmeas k).pow_const 2) |>.div_const 2
  have hcoordinate (k : Fin n) : Integrable (fun z ↦ Real.exp (c * Q k z)) μ := by
    have hlaw := initialization_standardizedOutputAmplitude_hasLaw n r hn k
    have hGaussianIntegral : Integrable
        (fun x : ℝ ↦ Real.exp (c * weight k * x ^ 2 / 2))
        (gaussianReal 0 (1 / 3 : NNReal)) :=
      integrable_exp_mul_sq_div_two_gaussianReal_zero (c * weight k)
        (mul_nonneg hc (hweight k)) (1 / 3 : NNReal) (by
          have h := hcv k
          norm_num at h ⊢
          exact h)
    rw [← hlaw.map_eq] at hGaussianIntegral
    have hcomp := (integrable_map_measure hGaussianIntegral.aestronglyMeasurable
      hlaw.aemeasurable).mp hGaussianIntegral
    change Integrable (fun z ↦ Real.exp (c * weight k * (X k z) ^ 2 / 2)) μ at hcomp
    apply hcomp.congr
    filter_upwards with z
    dsimp only [Q]
    congr 1
    ring
  have hsum := hQ.integrable_exp_mul_sum hQmeas (s := Finset.univ)
    (fun k _ ↦ hcoordinate k)
  change Integrable (fun z ↦ Real.exp (c * ∑ k, Q k z)) μ
  simpa only [Finset.sum_apply] using hsum

end

end MMNNTrain
