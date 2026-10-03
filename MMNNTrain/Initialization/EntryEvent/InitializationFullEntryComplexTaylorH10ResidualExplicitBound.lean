import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10ResidualBound
import MMNNTrain.Initialization.SourceOutput.InitializationSourceNormalizationCancellation
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexEnvelopeResponseFactor

/-!
The explicit polynomial bound for the full source-normalized Cauchy residual.
All finite derivative, row, and source-normalization factors have now been
collected into one scalar expression.
-/

namespace MMNNTrain

noncomputable section

/-- For nonzero width, degree at least ten, and nonnegative outer-weight cap,
the full source-normalized residual is controlled by its output Cauchy
amplitude, the degree-eleven polynomial loss, and `sqrt(1 + r W²)`. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
    (n r : ℕ) (W H : ℝ) (M : ℕ) (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W) :
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
      n r W H M ≤
      √(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2) := by
  let c : ℝ := |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ)
  let P : ℝ := (M + 1 : ℝ) ^ 11
  have hc : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hP : 0 ≤ P := by
    dsimp only [P]
    positivity
  have hres :=
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le
      n r W H M hM hW
  change entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
      n r W H M ≤
      √(n : ℝ) * √(
        (c * entryComplexOuterFeatureRadiusTwoEnvelope n r W H * P) ^ 2 +
        (r : ℝ) *
          (c * entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H * P) ^ 2)
    at hres
  rw [sqrt_entryComplexOuterFeature_response_commonFactor_sq n r W H c P hc hP] at hres
  calc
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
        n r W H M ≤
        √(n : ℝ) *
          (c * entryComplexOuterFeatureRadiusTwoEnvelope n r W H * P *
            √(1 + (r : ℝ) * W ^ 2)) := hres
    _ = √(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2) := by
      dsimp only [c, P]
      calc
        Real.sqrt (n : ℝ) *
            (|(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) *
              entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
              (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) =
            (Real.sqrt (n : ℝ) * |(Real.sqrt (n : ℝ))⁻¹|) *
              (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
                (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) := by ring
        _ = _ := by
          rw [sourceNormalization_sqrt_mul_abs_inv_eq_one n hn]
          ring

end

end MMNNTrain
