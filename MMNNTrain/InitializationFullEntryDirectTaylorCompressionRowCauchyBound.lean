import MMNNTrain.InitializationFullEntryComplexRowH10JetAggregation
import MMNNTrain.InitializationSourceDirectTaylorH10HilbertSchmidtBound
import MMNNTrain.InitializationDirectTaylorNonAmplitudeInvariance

/-!
The full-entry direct-Taylor compression error with its literal row-wise
complex-Cauchy `H^10` finite aggregation.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On full entry, the squared source direct-Taylor compression error is
bounded by Euclidean amplitude energy times the literal row-wise output and
response Cauchy `H^10` finite sum. -/
theorem fullEntryEvent_norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le_rowCauchy
    {n r : ℕ} (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (ξ : Fin n → ℝ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeL2HilbertContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression
        (nonAmplitudeEnvironmentTuple n r z) M ξ :
        InitialAmplitudeL2HilbertField r)‖ ^ 2 ≤
      (∑ k, ξ k ^ 2) *
        ((∑ k, (|(Real.sqrt (n : ℝ))⁻¹| *
          √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
            (entryComplexOuterFeatureRowRadiusTwoEnvelope H
              (decodeInitialization z).1 (decodeInitialization z).2 k)
            (2 : ℝ)⁻¹ m ^ 2)) ^ 2) +
        (∑ i, ∑ k, (|(Real.sqrt (n : ℝ))⁻¹| *
          √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
            (|(decodeInitialization z).1.outerWeight k i| *
              entryComplexOuterFeatureRowRadiusTwoEnvelope H
                (decodeInitialization z).1 (decodeInitialization z).2 k)
            (2 : ℝ)⁻¹ m ^ 2)) ^ 2)) := by
  have hcompression :=
    norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le_H10JetHSNorm
      (nonAmplitudeEnvironmentTuple n r z) M ξ hM
  rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_eq_nonAmplitudeEnvironmentLift
    z M hM] at hcompression
  have hrow :=
    fullEntryEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_sq_le_rowCauchy
      B A W H hz M hM
  calc
    ‖sourceInitialAmplitudeL2HilbertContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression
        (nonAmplitudeEnvironmentTuple n r z) M ξ :
        InitialAmplitudeL2HilbertField r)‖ ^ 2 ≤
        (∑ k, ξ k ^ 2) *
          sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
            (decodeInitialization z).1 (decodeInitialization z).2 M hM ^ 2 :=
      hcompression
    _ ≤ (∑ k, ξ k ^ 2) *
        ((∑ k, (|(Real.sqrt (n : ℝ))⁻¹| *
          √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
            (entryComplexOuterFeatureRowRadiusTwoEnvelope H
              (decodeInitialization z).1 (decodeInitialization z).2 k)
            (2 : ℝ)⁻¹ m ^ 2)) ^ 2) +
        (∑ i, ∑ k, (|(Real.sqrt (n : ℝ))⁻¹| *
          √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
            (|(decodeInitialization z).1.outerWeight k i| *
              entryComplexOuterFeatureRowRadiusTwoEnvelope H
                (decodeInitialization z).1 (decodeInitialization z).2 k)
            (2 : ℝ)⁻¹ m ^ 2)) ^ 2)) :=
      mul_le_mul_of_nonneg_left hrow
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end

end MMNNTrain
