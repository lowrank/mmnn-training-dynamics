import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorNullCauchy
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10EnvelopeHSFactor

/-!
The direct-Taylor null-sector source tail with its common geometric Cauchy
factor exposed explicitly.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On full entry, the source operator restricted to the direct-Taylor null
sector is bounded by the radius-two factor times the finite residual field. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_complex_factor
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r W H M := by
  rw [← entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor]
  exact
    fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_complex
      B A W H hH z hz M hM

end

end MMNNTrain
