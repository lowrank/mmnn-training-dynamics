import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10ExplicitTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorDegreeCertificate

/-!
The fully explicit scalar degree certificate obtained from the complex-Cauchy
tail. It is an interface for a chosen degree and tolerance, not a logarithmic
degree-selection theorem.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A degree certificate using the fully explicit geometric-times-polynomial
complex-Cauchy tail expression. -/
def FullEntryDirectTaylorExplicitTailDegreeCertificate
    (n r : ℕ) (W H : ℝ) (M : ℕ) (ε : ℝ) : Prop :=
  10 ≤ M ∧
    ((2 : ℝ)⁻¹) ^ (M + 1) *
      (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) ≤ ε

/-- The explicit scalar tail certificate supplies the existing residual-form
degree certificate once the nonzero-width and nonnegative-weight hypotheses
needed for the explicit residual estimate are available. -/
theorem fullEntryDirectTaylorExplicitTailDegreeCertificate_to_degreeCertificate
    (n r : ℕ) (W H : ℝ) (M : ℕ) (ε : ℝ) (hn : n ≠ 0) (hW : 0 ≤ W)
    (hcertificate : FullEntryDirectTaylorExplicitTailDegreeCertificate n r W H M ε) :
    FullEntryDirectTaylorDegreeCertificate n r W H M ε := by
  refine ⟨hcertificate.1, ?_⟩
  calc
    ((2 : ℝ)⁻¹) ^ (M + 1) *
        entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r W H M ≤
        ((2 : ℝ)⁻¹) ^ (M + 1) *
          (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
            (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
          n r W H M hn hcertificate.1 hW)
        (by positivity)
    _ ≤ ε := hcertificate.2

/-- An explicit scalar tail certificate bounds the entire Euclidean
direct-Taylor source error operator by its stated tolerance. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_explicitTailDegreeCertificate
    {n r : ℕ} (B A W H : ℝ) (hn : n ≠ 0) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (ε : ℝ)
    (hcertificate : FullEntryDirectTaylorExplicitTailDegreeCertificate n r W H M ε) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ ε :=
  fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_degreeCertificate
    B A W H hH z hz M ε
      (fullEntryDirectTaylorExplicitTailDegreeCertificate_to_degreeCertificate
        n r W H M ε hn hW hcertificate)

/-- The same explicit scalar tail certificate bounds the source operator on
the direct-Taylor null spectral sector by its stated tolerance. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_of_explicitTailDegreeCertificate
    {n r : ℕ} (B A W H : ℝ) (hn : n ≠ 0) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (ε : ℝ)
    (hcertificate : FullEntryDirectTaylorExplicitTailDegreeCertificate n r W H M ε) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤ ε :=
  fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_of_degreeCertificate
    B A W H hH z hz M ε
      (fullEntryDirectTaylorExplicitTailDegreeCertificate_to_degreeCertificate
        n r W H M ε hn hW hcertificate)

end

end MMNNTrain
