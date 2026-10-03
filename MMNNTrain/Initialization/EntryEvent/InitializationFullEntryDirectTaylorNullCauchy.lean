import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorEuclideanErrorCauchy
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorThresholdSubspaces

/-!
The direct-Taylor null spectral sector is controlled by the existing
full-entry Cauchy error envelope. This is a deterministic cancellation and
operator-norm transfer only.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the null sector of the direct Taylor compression, the Euclidean source
field is exactly the Euclidean direct-Taylor error. -/
theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_eq_error
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
      (sourceDirectTaylorNullSingularProjection e M) =
    (sourceInitialAmplitudeDirectTaylorEuclideanError e M).comp
      (sourceDirectTaylorNullSingularProjection e M) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sourceInitialAmplitudeDirectTaylorEuclideanError_apply]
  have hzero : sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M
      ((sourceDirectTaylorNullSingularProjection e M).toLinearMap x) = 0 := by
    rw [← LinearMap.comp_apply]
    exact LinearMap.congr_fun
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_comp_nullProjection e M) x
  change sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M
    (sourceDirectTaylorNullSingularProjection e M x) = 0 at hzero
  rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply,
    hzero]
  simp

/-- On full entry, the source operator restricted to the direct-Taylor null
sector is bounded by the existing complex-Cauchy direct-error envelope. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_complex
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤
      entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r W H M := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let E := entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm n r W H M
  have hE : 0 ≤ E := by
    dsimp only [E]
    unfold entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    exact Real.sqrt_nonneg _
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_eq_error]
  apply ContinuousLinearMap.opNorm_le_bound _ hE
  intro x
  calc
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M
        (sourceDirectTaylorNullSingularProjection e M x)‖ ≤
      ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ *
        ‖sourceDirectTaylorNullSingularProjection e M x‖ :=
      (sourceInitialAmplitudeDirectTaylorEuclideanError e M).le_opNorm _
    _ ≤ E * ‖sourceDirectTaylorNullSingularProjection e M x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
        B A W H hH z hz M hM
    _ ≤ E * ‖x‖ := by
      apply mul_le_mul_of_nonneg_left _ hE
      rw [sourceDirectTaylorNullSingularProjection]
      exact (sourceDirectTaylorNullSingularSubspace e M).norm_starProjection_apply_le x

end

end MMNNTrain
