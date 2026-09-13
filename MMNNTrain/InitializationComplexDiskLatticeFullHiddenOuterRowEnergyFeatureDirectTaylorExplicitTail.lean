import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyH10ExplicitResidual
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorOperatorFactor
import MMNNTrain.InitializationExplicitTailDegreeExistence

/-!
The explicit geometric-times-polynomial direct-Taylor tail on the full-hidden
outer-row-energy event.  Degree selection remains a scalar certificate; no
mesh, probability, covariance-ridge, or training-rate conclusion is made.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The assembled row-energy Cauchy field has the explicit
geometric-times-polynomial tail. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (M : ℕ)
    (hn : n ≠ 0) (hM : 10 ≤ M) (hσ : 0 ≤ σ) :
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
      n r N energyBound ε σ M ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
            n r N energyBound ε σ *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ)) := by
  rw [initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor]
  exact mul_le_mul_of_nonneg_left
    (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
      n r N energyBound ε σ M hn hM hσ)
    (by positivity)

/-- On the radius-seven full-hidden outer-row-energy event, the source
direct-Taylor error operator has the displayed explicit Cauchy tail. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_explicit
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hn : n ≠ 0) (hM : 10 ≤ M) (hσ : 0 ≤ σ) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
            n r N energyBound ε σ *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ)) := by
  calc
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤
        ((2 : ℝ)⁻¹) ^ (M + 1) *
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
            n r N energyBound ε σ M :=
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_factor
        N nodeBound energyBound biasBound ε σ z hN hz M hM
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
        n r N energyBound ε σ M hn hM hσ)
      (by positivity)

/-- The same explicit tail controls the source operator on the direct-Taylor
null spectral sector. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_explicit
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (hn : n ≠ 0) (hM : 10 ≤ M) (hσ : 0 ≤ σ) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
            n r N energyBound ε σ *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ)) := by
  calc
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤
        ((2 : ℝ)⁻¹) ^ (M + 1) *
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
            n r N energyBound ε σ M :=
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_factor
        N nodeBound energyBound biasBound ε σ z hN hz M hM
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
        n r N energyBound ε σ M hn hM hσ)
      (by positivity)

/-- A scalar degree certificate for the explicit row-energy Cauchy tail. -/
def InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) (M : ℕ)
    (tolerance : ℝ) : Prop :=
  10 ≤ M ∧
    ((2 : ℝ)⁻¹) ^ (M + 1) *
      (√(11 : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
          n r N energyBound ε σ *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ)) ≤ tolerance

/-- The scalar row-energy degree certificate bounds the source direct-Taylor
error operator on the corresponding full-hidden event. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_explicitTailDegreeCertificate
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (tolerance : ℝ) (hn : n ≠ 0) (hσ : 0 ≤ σ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound ε σ M tolerance) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ tolerance :=
  (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_explicit
    N nodeBound energyBound biasBound ε σ z hN hz M hn hcertificate.1 hσ).trans
    hcertificate.2

/-- The same scalar certificate bounds the direct-Taylor null sector. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_of_explicitTailDegreeCertificate
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (M : ℕ) (tolerance : ℝ) (hn : n ≠ 0) (hσ : 0 ≤ σ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound ε σ M tolerance) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤ tolerance :=
  (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_explicit
    N nodeBound energyBound biasBound ε σ z hN hz M hn hcertificate.1 hσ).trans
    hcertificate.2

/-- For fixed scalar parameters, the explicit row-energy Cauchy degree
certificate is inhabited at every positive tolerance.  This is neither a
logarithmic-degree nor a width-uniform rate statement. -/
theorem exists_initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
    (n r : ℕ) (N : ℕ) (energyBound ε σ tolerance : ℝ)
    (htolerance : 0 < tolerance) :
    ∃ M : ℕ,
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound ε σ M tolerance := by
  let C : ℝ := √(11 : ℝ) *
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
      n r N energyBound ε σ *
    √(1 + (r : ℝ) * σ)
  obtain ⟨M, hM, htail⟩ :=
    exists_invTwo_pow_succ_mul_pow_eleven_mul_le C tolerance htolerance
  refine ⟨M, hM, ?_⟩
  change ((2 : ℝ)⁻¹) ^ (M + 1) *
      (√(11 : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
          n r N energyBound ε σ *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ)) ≤ tolerance
  calc
    ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
            n r N energyBound ε σ *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * σ)) =
        ((2 : ℝ)⁻¹) ^ (M + 1) * (C * (M + 1 : ℝ) ^ 11) := by
      dsimp only [C]
      ring
    _ ≤ tolerance := htail

end

end MMNNTrain
