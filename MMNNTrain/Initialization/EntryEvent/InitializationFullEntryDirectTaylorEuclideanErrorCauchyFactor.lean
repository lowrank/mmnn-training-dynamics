import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorEuclideanErrorCauchy
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10EnvelopeHSFactor

/-!
The full-entry Euclidean direct-Taylor error has its geometric Cauchy factor
exposed explicitly.  Degree selection is intentionally left conditional on
the displayed residual envelope.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On full entry, the Euclidean direct-Taylor error operator is bounded by
the explicit radius-two factor times the finite residual envelope. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex_factor
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r W H M := by
  rw [← entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor]
  exact fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
    B A W H hH z hz M hM

end

end MMNNTrain
