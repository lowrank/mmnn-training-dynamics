import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeQuadraticLaplace
import Mathlib.Probability.Moments.Basic

/-!
Positive Chernoff tails for weighted standardized output-amplitude energy.

This is the upper-tail companion to the existing lower-tail module.  It is a
finite-coordinate result; a later spectral argument may apply it after
diagonalizing a finite-rank source-output covariance.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A nonnegative weighted squared standardized-output-amplitude energy has
the exact positive-Chernoff upper tail below every coordinate variance
threshold. -/
theorem initialization_standardizedOutputAmplitude_weighted_sq_measureReal_ge_chernoff
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) (threshold c : ℝ)
    (hc : 0 ≤ c) (hweight : ∀ k, 0 ≤ weight k)
    (hcv : ∀ k, c * weight k * (1 / 3 : ℝ) < 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ ∑ k, weight k *
        initializationStandardizedOutputAmplitudeVector n r z k ^ 2} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμprob
  let energy : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    ∑ k, weight k * initializationStandardizedOutputAmplitudeVector n r z k ^ 2
  let s : ℝ := c / 2
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    positivity
  have hkernel_integrable : Integrable (fun z ↦ Real.exp (s * energy z)) μ := by
    have h := initialization_standardizedOutputAmplitude_integrable_exp_weighted_sq_sum_div_two
      n r hn weight c hc hweight hcv
    convert h using 1
    funext z
    dsimp [s, energy]
    congr 1
    simp only [Finset.mul_sum]
    ring_nf
  have hmgf : mgf energy μ s =
      ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
    unfold mgf
    calc
      ∫ z, Real.exp (s * energy z) ∂μ =
          ∫ z, Real.exp (c * ∑ k, weight k *
            initializationStandardizedOutputAmplitudeVector n r z k ^ 2 / 2) ∂μ := by
              apply integral_congr_ae
              filter_upwards with z
              congr 1
              dsimp [s, energy]
              simp only [Finset.mul_sum]
              ring_nf
      _ = ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ :=
        initialization_standardizedOutputAmplitude_integral_exp_weighted_sq_sum_div_two
          n r hn weight c hc hweight hcv
  change μ.real {z | threshold ≤ energy z} ≤ _
  calc
    μ.real {z | threshold ≤ energy z} ≤ Real.exp (-s * threshold) * mgf energy μ s :=
      measure_ge_le_exp_mul_mgf threshold hs_nonneg hkernel_integrable
    _ = Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
          rw [hmgf]
          congr 2
          dsimp [s]
          ring

end

end MMNNTrain
