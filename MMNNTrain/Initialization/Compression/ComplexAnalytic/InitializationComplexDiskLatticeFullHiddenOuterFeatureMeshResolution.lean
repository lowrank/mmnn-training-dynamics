import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTail

/-!
A deterministic mesh-resolution interface for the radius-seven full-hidden
outer-feature Cauchy amplitude.  It deliberately records a supplied scalar
bound instead of selecting a mesh size or asserting a rate.
-/

namespace MMNNTrain

noncomputable section

/-- A declared upper bound for the radius-seven lattice interpolation term in
the full-hidden outer-feature Cauchy amplitude. -/
def InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
    (n r N : ℕ) (energyBound W D : ℝ) : Prop :=
  0 ≤ D ∧
    (r : ℝ) * W * √energyBound * √(n : ℝ) * Real.exp 7 * (14 / N) ≤ D

/-- A deterministic mesh-resolution certificate bounds the radius-seven
outer-feature Cauchy amplitude by the corresponding scalar exponential. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude_le_exp_of_meshResolution
    (n r N : ℕ) (energyBound meshError W D : ℝ)
    (hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N energyBound W D) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
      n r N energyBound meshError W ≤ Real.exp (Real.pi + meshError + D) := by
  apply Real.exp_le_exp.mpr
  linarith [hresolution.2]

/-- With a nonnegative outer-weight scale, the same certificate bounds the
response-column Cauchy amplitude. -/
theorem initializationComplexDiskLatticeFullHiddenOuterWeightCosineFeatureCauchyAmplitude_le_exp_of_meshResolution
    (n r N : ℕ) (energyBound meshError W D : ℝ) (hW : 0 ≤ W)
    (hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N energyBound W D) :
    initializationComplexDiskLatticeFullHiddenOuterWeightCosineFeatureCauchyAmplitude
      n r N energyBound meshError W ≤ W * Real.exp (Real.pi + meshError + D) := by
  unfold initializationComplexDiskLatticeFullHiddenOuterWeightCosineFeatureCauchyAmplitude
  exact mul_le_mul_of_nonneg_left
    (initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude_le_exp_of_meshResolution
      n r N energyBound meshError W D hresolution) hW

private theorem explicitFullHiddenOuterFeatureCauchyTail_le_exp_of_meshResolution
    (n r N : ℕ) (energyBound meshError W D : ℝ) (M : ℕ)
    (hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N energyBound W D) :
    ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
            n r N energyBound meshError W *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) := by
  gcongr
  exact initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude_le_exp_of_meshResolution
    n r N energyBound meshError W D hresolution

/-- The Hilbert--Schmidt direct-Taylor Cauchy tail inherits the deterministic
radius-seven mesh-resolution amplitude bound. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit_of_meshResolution
    (n r N : ℕ) (energyBound meshError W D : ℝ) (M : ℕ)
    (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W)
    (hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N energyBound W D) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
      n r N energyBound meshError W M ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) := by
  calc
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r N energyBound meshError W M ≤
        ((2 : ℝ)⁻¹) ^ (M + 1) *
          (√(11 : ℝ) *
            initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
              n r N energyBound meshError W *
            (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) :=
      initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit
        n r N energyBound meshError W M hn hM hW
    _ ≤ ((2 : ℝ)⁻¹) ^ (M + 1) *
          (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
            (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) := by
      exact explicitFullHiddenOuterFeatureCauchyTail_le_exp_of_meshResolution
        n r N energyBound meshError W D M hresolution

/-- On the full-hidden event, the source direct-Taylor error operator is
bounded by the mesh-resolution-substituted explicit Cauchy tail. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_explicit_of_meshResolution
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W D : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (M : ℕ) (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W)
    (hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N energyBound W D) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) :=
  (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_explicit
    N nodeBound energyBound biasBound meshError W z hN hz M hn hM hW).trans
    (explicitFullHiddenOuterFeatureCauchyTail_le_exp_of_meshResolution
      n r N energyBound meshError W D M hresolution)

/-- The same substituted tail controls the source operator on the
direct-Taylor null spectral sector. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_explicit_of_meshResolution
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W D : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (M : ℕ) (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W)
    (hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N energyBound W D) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) :=
  (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_explicit
    N nodeBound energyBound biasBound meshError W z hN hz M hn hM hW).trans
    (explicitFullHiddenOuterFeatureCauchyTail_le_exp_of_meshResolution
      n r N energyBound meshError W D M hresolution)

end

end MMNNTrain
