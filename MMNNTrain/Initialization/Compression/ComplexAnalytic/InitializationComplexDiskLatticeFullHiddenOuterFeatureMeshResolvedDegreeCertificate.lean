import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution

/-!
A scalar degree certificate after the radius-seven lattice error has been
replaced by a declared mesh-resolution bound.  This interface deliberately
does not choose the mesh or turn its fixed-parameter existence statement into
a logarithmic degree schedule.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A direct-Taylor degree whose radius-seven Cauchy tail is small after the
lattice interpolation contribution has been bounded by `D`. -/
def InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
    (_n r _N : ℕ) (_energyBound meshError W D : ℝ) (M : ℕ)
    (tolerance : ℝ) : Prop :=
  10 ≤ M ∧
    ((2 : ℝ)⁻¹) ^ (M + 1) *
      (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) ≤ tolerance

/-- A mesh-resolved degree certificate bounds the full source direct-Taylor
error operator on the radius-seven full-hidden event. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_meshResolvedDegreeCertificate
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W D : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (M : ℕ) (tolerance : ℝ) (hn : n ≠ 0) (hW : 0 ≤ W)
    (hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N energyBound W D)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
        n r N energyBound meshError W D M tolerance) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ tolerance :=
  (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_explicit_of_meshResolution
    N nodeBound energyBound biasBound meshError W D z hN hz M hn hcertificate.1 hW
    hresolution).trans hcertificate.2

/-- The same mesh-resolved degree certificate bounds the source operator on
the direct-Taylor null spectral sector. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_of_meshResolvedDegreeCertificate
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W D : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (M : ℕ) (tolerance : ℝ) (hn : n ≠ 0) (hW : 0 ≤ W)
    (hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N energyBound W D)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
        n r N energyBound meshError W D M tolerance) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤ tolerance :=
  (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_explicit_of_meshResolution
    N nodeBound energyBound biasBound meshError W D z hN hz M hn hcertificate.1 hW
    hresolution).trans hcertificate.2

/-- For fixed scalar parameters, a mesh-resolved degree certificate exists
at every positive tolerance.  This nonquantitative result neither selects a
mesh nor supplies a rate in the width. -/
theorem exists_initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
    (n r N : ℕ) (energyBound meshError W D tolerance : ℝ)
    (htolerance : 0 < tolerance) :
    ∃ M : ℕ,
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
        n r N energyBound meshError W D M tolerance := by
  let C : ℝ := √(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
    √(1 + (r : ℝ) * W ^ 2)
  obtain ⟨M, hM, htail⟩ :=
    exists_invTwo_pow_succ_mul_pow_eleven_mul_le C tolerance htolerance
  refine ⟨M, hM, ?_⟩
  change ((2 : ℝ)⁻¹) ^ (M + 1) *
      (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) ≤ tolerance
  calc
    ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) =
        ((2 : ℝ)⁻¹) ^ (M + 1) * (C * (M + 1 : ℝ) ^ 11) := by
      dsimp only [C]
      ring
    _ ≤ tolerance := htail

end

end MMNNTrain
