import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10OutputResidualBound
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10ResponseResidualBound
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10ResidualAggregation
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexEnvelopeAggregation

/-!
The full finite residual envelope obtained by aggregating the concrete
output and response polynomial bounds.  Source-normalization cancellation is
kept as a separate arithmetic step.
-/

namespace MMNNTrain

noncomputable section

/-- For degree at least ten and nonnegative outer-weight scale, the full
residual Hilbert--Schmidt envelope is bounded by the exact width-factorized
aggregation of the two concrete polynomial component bounds. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le
    (n r : ℕ) (W H : ℝ) (M : ℕ) (hM : 10 ≤ M) (hW : 0 ≤ W) :
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
      n r W H M ≤
      √(n : ℝ) * √(
        (|(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) *
          entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1 : ℝ) ^ 11) ^ 2 +
        (r : ℝ) *
          (|(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) *
            entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H *
            (M + 1 : ℝ) ^ 11) ^ 2) := by
  let U := |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) *
    entryComplexOuterFeatureRadiusTwoEnvelope n r W H * (M + 1 : ℝ) ^ 11
  let V := |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) *
    entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H *
      (M + 1 : ℝ) ^ 11
  calc
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
        n r W H M ≤ √((n : ℝ) * U ^ 2 + (r : ℝ) * (n : ℝ) * V ^ 2) :=
      entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_of_component_le
        n r W H M U V
        (entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope_le
          n r W H M hM)
        (entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope_le
          n r W H M hM hW)
    _ = √(n : ℝ) * √(U ^ 2 + (r : ℝ) * V ^ 2) :=
      sqrt_nat_weighted_output_response_sq_sum_eq n r U V

end

end MMNNTrain
