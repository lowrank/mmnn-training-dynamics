import MMNNTrain.InitializationFullEntryComplexRowCauchyH10Tail
import MMNNTrain.InitializationDirectTaylorH10HeterogeneousAggregation

/-!
Literal finite row-wise aggregation of the standardized source direct-Taylor
`H^10` jets. This retains the row envelopes and outer-weight entries exactly.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On full entry, the squared standardized Hilbert--Schmidt direct-Taylor
jet error is bounded by the literal finite sums of the row-wise output and
response Cauchy `H^10` envelopes. -/
theorem fullEntryEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_sq_le_rowCauchy
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
      (decodeInitialization z).1 (decodeInitialization z).2 M hM ^ 2 ≤
      (∑ k, (|(Real.sqrt (n : ℝ))⁻¹| *
        √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
          (entryComplexOuterFeatureRowRadiusTwoEnvelope H
            (decodeInitialization z).1 (decodeInitialization z).2 k)
          (2 : ℝ)⁻¹ m ^ 2)) ^ 2) +
      (∑ i, ∑ k, (|(Real.sqrt (n : ℝ))⁻¹| *
        √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
          (|(decodeInitialization z).1.outerWeight k i| *
            entryComplexOuterFeatureRowRadiusTwoEnvelope H
              (decodeInitialization z).1 (decodeInitialization z).2 k)
          (2 : ℝ)⁻¹ m ^ 2)) ^ 2) := by
  let fixed := (decodeInitialization z).1
  let trainable := (decodeInitialization z).2
  let U : Fin n → ℝ := fun k => |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
      (entryComplexOuterFeatureRowRadiusTwoEnvelope H fixed trainable k)
      (2 : ℝ)⁻¹ m ^ 2)
  let V : Fin n → Fin r → ℝ := fun k i => |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
      (|fixed.outerWeight k i| *
        entryComplexOuterFeatureRowRadiusTwoEnvelope H fixed trainable k)
      (2 : ℝ)⁻¹ m ^ 2)
  have hU : ∀ k, ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
      fixed trainable none k M hM‖ ≤ U k := by
    intro k
    change normalizedIntervalH10Norm
      (fun x => (Real.sqrt (n : ℝ))⁻¹ *
        initialAmplitudeDirectTaylorRemainderFunction fixed trainable none k M x)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff fixed trainable none k M hM) ≤ U k
    rw [normalizedIntervalH10Norm_const_mul
      (Real.sqrt (n : ℝ))⁻¹
      (initialAmplitudeDirectTaylorRemainderFunction fixed trainable none k M)
      (initialAmplitudeDirectTaylorRemainderContDiff fixed trainable none k M hM)]
    simpa only [U, initialAmplitudeDirectTaylorRemainderFunction] using
      mul_le_mul_of_nonneg_left
        (fullEntryEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_row
          B A W H hz k M hM)
        (abs_nonneg _)
  have hV : ∀ k i, ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
      fixed trainable (some i) k M hM‖ ≤ V k i := by
    intro k i
    change normalizedIntervalH10Norm
      (fun x => (Real.sqrt (n : ℝ))⁻¹ *
        initialAmplitudeDirectTaylorRemainderFunction fixed trainable (some i) k M x)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff fixed trainable (some i) k M hM) ≤ V k i
    rw [normalizedIntervalH10Norm_const_mul
      (Real.sqrt (n : ℝ))⁻¹
      (initialAmplitudeDirectTaylorRemainderFunction fixed trainable (some i) k M)
      (initialAmplitudeDirectTaylorRemainderContDiff fixed trainable (some i) k M hM)]
    simpa only [V, initialAmplitudeDirectTaylorRemainderFunction] using
      mul_le_mul_of_nonneg_left
        (fullEntryEvent_normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_row
          B A W H hz k i M hM)
        (abs_nonneg _)
  change sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm fixed trainable M hM ^ 2 ≤ _
  simpa only [U, V] using
    (sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_sq_le_of_heterogeneous_bounds
      fixed trainable M hM U V hU hV)

end

end MMNNTrain
