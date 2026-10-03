import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate
import MMNNTrain.Initialization.Fields.Uniform.InitializationMeshResolvedStrictComplementFiberTail

/-!
The tail-calibrated radius-seven event is a named presentation of the
mesh-resolved good event used by the strict-complement fiber estimate.  This
module transports membership in that calibrated event to the conditional
Markov tail, and then specializes the transport to the canonical mesh and its
existing degree-certificate interface.  It makes no new probability, width,
or degree-selection claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Membership in the tail-calibrated outer-feature event supplies the
strict-complement conditional fiber Markov tail whenever the displayed
mesh-resolution and degree certificates are available. -/
theorem
    initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_fiberMarkovTail
    {n r M : ℕ} (N : ℕ) {δ : ℝ} (D tau tolerance : ℝ)
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ)
    (hn : n ≠ 0) (htau : 0 ≤ tau)
    (hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r N
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ) D)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
      n r N
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
        (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
          (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
          (complexDiskLatticeEnergyThreshold n r (δ / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
      D M tolerance)
    {radius : ℝ} (hradius : 0 < radius) :
    initializationActualStrictEnvironmentHighComplementKernel n r M tau
      (nonAmplitudeEnvironmentTuple n r z, high)
      {u | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) u‖} ≤
      ENNReal.ofReal
        ((1 / 3 : ℝ) *
          (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) ^ 2 / radius ^ 2) := by
  apply meshResolvedFeatureGoodEvent_strictComplement_fiberMarkovTail
    N
    (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
    (complexDiskLatticeEnergyThreshold n r (δ / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
      (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
        (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
    D tau tolerance z high hN
  · simpa only [initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent] using hz
  · exact hn
  · exact Real.sqrt_nonneg _
  · exact htau
  · exact hresolution
  · exact hcertificate
  · exact hradius

/-- At the canonical calibrated mesh, the existing general-`δ` degree
certificate and the ceiling mesh certificate discharge all deterministic
inputs to the tail-calibrated strict-complement fiber Markov bound. -/
theorem
    initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_fiberMarkovTail
    {n r M : ℕ} {δ D tau tolerance : ℝ}
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D) δ)
    (hn : n ≠ 0) (hD : 0 < D) (htau : 0 ≤ tau)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate
      n r δ D M tolerance)
    {radius : ℝ} (hradius : 0 < radius) :
    initializationActualStrictEnvironmentHighComplementKernel n r M tau
      (nonAmplitudeEnvironmentTuple n r z, high)
      {u | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) u‖} ≤
      ENNReal.ofReal
        ((1 / 3 : ℝ) *
          (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) ^ 2 / radius ^ 2) := by
  apply
    initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_fiberMarkovTail
    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
    D tau tolerance z high
    (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos n r
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ) D)
    hz hn htau
  · exact initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution_of_choice
      n r
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
      D (Real.sqrt_nonneg _) hD
  · exact hcertificate
  · exact hradius

end

end MMNNTrain
