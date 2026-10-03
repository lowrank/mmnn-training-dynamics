import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeQuadraticLaplace
import Mathlib.Probability.Moments.Basic

/-!
A fixed-weight Chernoff lower tail for standardized output-amplitude squares.

Together with the exact quadratic Laplace product, this is the scalar
probability input for a future truncated covariance argument.  It is not an
operator concentration theorem and makes no uniform chart assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Every nonnegative weighted square of the independent standardized output amplitudes has the
exact one-parameter Chernoff lower-tail bound supplied by its product Laplace transform. -/
theorem initialization_standardizedOutputAmplitude_weighted_sq_measureReal_le_chernoff
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) (threshold c : ℝ) (hc : 0 ≤ c)
    (hweight : ∀ k, 0 ≤ weight k) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | ∑ k, weight k * initializationStandardizedOutputAmplitudeVector n r z k ^ 2 ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        ∏ k, (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμprob
  let energy : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    ∑ k, weight k * initializationStandardizedOutputAmplitudeVector n r z k ^ 2
  let s : ℝ := -(c / 2)
  have hcoordinate_meas (k : Fin n) : Measurable
      (fun z ↦ initializationStandardizedOutputAmplitudeVector n r z k) := by
    simpa [Function.comp_def, initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector] using
      (continuous_const_mul (Real.sqrt (n : ℝ))).measurable.comp
        (measurable_pi_apply (.outputAmplitude k : InitializationCoordinate n r))
  have henergy_meas : Measurable energy := by
    apply Finset.measurable_sum
    intro k _
    have hproduct : Measurable (fun z ↦
        initializationStandardizedOutputAmplitudeVector n r z k *
          initializationStandardizedOutputAmplitudeVector n r z k) :=
      (hcoordinate_meas k).mul (hcoordinate_meas k)
    simpa [pow_two] using hproduct.const_mul (weight k)
  have henergy_nonneg (z : InitializationCoordinate n r → ℝ) : 0 ≤ energy z := by
    dsimp [energy]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hweight k) (sq_nonneg _)
  have hs_nonpos : s ≤ 0 := by
    dsimp [s]
    linarith
  have hkernel_meas : Measurable (fun z ↦ Real.exp (s * energy z)) :=
    Real.measurable_exp.comp (measurable_const.mul henergy_meas)
  have hkernel_integrable : Integrable (fun z ↦ Real.exp (s * energy z)) μ := by
    apply Integrable.of_bound hkernel_meas.aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hs_nonpos (henergy_nonneg z))
  have hmgf : mgf energy μ s =
      ∏ k, (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹ := by
    unfold mgf
    calc
      ∫ z, Real.exp (s * energy z) ∂μ =
          ∫ z, Real.exp (-∑ k, c * weight k *
            initializationStandardizedOutputAmplitudeVector n r z k ^ 2 / 2) ∂μ := by
              apply integral_congr_ae
              filter_upwards with z
              congr 1
              dsimp [s, energy]
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro k _
              ring
      _ = ∏ k, (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹ :=
        initialization_standardizedOutputAmplitude_integral_exp_neg_weighted_sq_sum_div_two
          n r hn weight c hc hweight
  change μ.real {z | energy z ≤ threshold} ≤ _
  calc
    μ.real {z | energy z ≤ threshold} ≤ Real.exp (-s * threshold) * mgf energy μ s :=
      measure_le_le_exp_mul_mgf threshold hs_nonpos hkernel_integrable
    _ = Real.exp (c * threshold / 2) *
        ∏ k, (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹ := by
          rw [hmgf]
          congr 2
          dsimp [s]
          ring

end

end MMNNTrain
