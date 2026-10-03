import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureCauchyH10Factor
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorOperatorCauchy
import MMNNTrain.Initialization.Schedules.InitializationExplicitTailDegreeExistence

/-!
The explicit geometric-times-polynomial direct-Taylor tail on the full-hidden
outer-feature event.  Degree selection remains a scalar certificate; the
nonquantitative existence result deliberately makes no logarithmic-rate
claim.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The assembled full-hidden Cauchy field has the explicit
geometric-times-polynomial tail. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit
    (n r : ℕ) (N : ℕ) (energyBound meshError W : ℝ) (M : ℕ)
    (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
      n r N energyBound meshError W M ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
            n r N energyBound meshError W *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) := by
  rw [initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor]
  exact mul_le_mul_of_nonneg_left
    (initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
      n r N energyBound meshError W M hn hM hW)
    (by positivity)

/-- On the radius-seven full-hidden outer-feature event, the source
direct-Taylor error operator has the displayed explicit Cauchy tail. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_explicit
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (M : ℕ) (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
            n r N energyBound meshError W *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) :=
  (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_complex
    N nodeBound energyBound biasBound meshError W z hN hz M hM).trans
    (initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit
      n r N energyBound meshError W M hn hM hW)

/-- The same explicit tail controls the source operator on the direct-Taylor
null spectral sector. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_explicit
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (M : ℕ) (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
            n r N energyBound meshError W *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) :=
  (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_complex
    N nodeBound energyBound biasBound meshError W z hN hz M hM).trans
    (initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit
      n r N energyBound meshError W M hn hM hW)

/-- A degree certificate for the explicit full-hidden outer-feature Cauchy
tail.  It records only a scalar smallness condition. -/
def InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTailDegreeCertificate
    (n r : ℕ) (N : ℕ) (energyBound meshError W : ℝ) (M : ℕ)
    (tolerance : ℝ) : Prop :=
  10 ≤ M ∧
    ((2 : ℝ)⁻¹) ^ (M + 1) *
      (√(11 : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
          n r N energyBound meshError W *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) ≤ tolerance

/-- The explicit scalar degree certificate bounds the source direct-Taylor
error operator on the full-hidden outer-feature event. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_explicitTailDegreeCertificate
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (M : ℕ) (tolerance : ℝ) (hn : n ≠ 0) (hW : 0 ≤ W)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound meshError W M tolerance) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ tolerance :=
  (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_explicit
    N nodeBound energyBound biasBound meshError W z hN hz M hn hcertificate.1 hW).trans
    hcertificate.2

/-- The same certificate bounds the direct-Taylor null sector. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_of_explicitTailDegreeCertificate
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (M : ℕ) (tolerance : ℝ) (hn : n ≠ 0) (hW : 0 ≤ W)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound meshError W M tolerance) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤ tolerance :=
  (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_explicit
    N nodeBound energyBound biasBound meshError W z hN hz M hn hcertificate.1 hW).trans
    hcertificate.2

/-- For fixed scalar parameters, the explicit full-hidden outer-feature
Cauchy degree certificate is inhabited at every positive tolerance.  This is
not a logarithmic-degree or width-uniform rate statement. -/
theorem exists_initializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTailDegreeCertificate
    (n r : ℕ) (N : ℕ) (energyBound meshError W tolerance : ℝ)
    (htolerance : 0 < tolerance) :
    ∃ M : ℕ,
      InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound meshError W M tolerance := by
  let C : ℝ := √(11 : ℝ) *
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
      n r N energyBound meshError W *
    √(1 + (r : ℝ) * W ^ 2)
  obtain ⟨M, hM, htail⟩ :=
    exists_invTwo_pow_succ_mul_pow_eleven_mul_le C tolerance htolerance
  refine ⟨M, hM, ?_⟩
  change ((2 : ℝ)⁻¹) ^ (M + 1) *
      (√(11 : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
          n r N energyBound meshError W *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) ≤ tolerance
  calc
    ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
            n r N energyBound meshError W *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) =
        ((2 : ℝ)⁻¹) ^ (M + 1) * (C * (M + 1 : ℝ) ^ 11) := by
      dsimp only [C]
      ring
    _ ≤ tolerance := htail

end

end MMNNTrain
