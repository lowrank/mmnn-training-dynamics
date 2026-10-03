import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorEuclideanErrorCauchyFactor
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorNullCauchyFactor

/-!
The exact scalar condition required to turn the factored full-entry Cauchy
tail into an `ε` operator bound.  It isolates degree selection from the
already compiled field and null-sector algebra.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A concrete degree is adequate for a full-entry direct-Taylor tail when
the displayed factored residual is at most the desired operator tolerance. -/
def FullEntryDirectTaylorDegreeCertificate
    (n r : ℕ) (W H : ℝ) (M : ℕ) (ε : ℝ) : Prop :=
  10 ≤ M ∧
    ((2 : ℝ)⁻¹) ^ (M + 1) *
      entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
        n r W H M ≤ ε

/-- A full-entry degree certificate bounds the entire Euclidean direct-Taylor
source error operator by its stated tolerance. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_degreeCertificate
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (ε : ℝ)
    (hcertificate : FullEntryDirectTaylorDegreeCertificate n r W H M ε) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ ε :=
  (fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex_factor
    B A W H hH z hz M hcertificate.1).trans hcertificate.2

/-- The same full-entry degree certificate bounds the source operator on the
direct-Taylor null sector by the stated tolerance. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_of_degreeCertificate
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (ε : ℝ)
    (hcertificate : FullEntryDirectTaylorDegreeCertificate n r W H M ε) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤ ε :=
  (fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_complex_factor
    B A W H hH z hz M hcertificate.1).trans hcertificate.2

end

end MMNNTrain
