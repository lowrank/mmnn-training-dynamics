import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceDirectTaylorHilbertSchmidtTail
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorNonAmplitudeInvariance
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree

/-!
The mesh-resolved coordinatewise Cauchy event controls the literal source
field on the actual measurable strict spectral complement.  This consumes the
existing deterministic mesh and degree certificates, but proves no width-rate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The mesh-resolved coordinatewise Cauchy event controls the actual strict
complement by its explicit Taylor tail plus the spectral cutoff term. -/
theorem meshResolvedFeatureGoodEvent_strictHighComplement_hs_le
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W D tau : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (hn : n ≠ 0) (hW : 0 ≤ W) (htau : 0 ≤ tau) (hM : 10 ≤ M)
    (hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r N energyBound W D) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) tau))) ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) +
        tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
  have hstrict := sourceInitialAmplitude_comp_strictHighComplement_H10Jet_hs_le
    (nonAmplitudeEnvironmentTuple n r z) tau htau hM
  rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_eq_nonAmplitudeEnvironmentLift
    z M hM] at hstrict
  have hfield :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le_of_complex
      N nodeBound energyBound biasBound meshError W z hN hz M hM
  exact hstrict.trans
    (add_le_add_left
      (hfield.trans
        (initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit_of_meshResolution
          n r N energyBound meshError W D M hn hM hW hresolution)) _)

/-- A mesh-resolved scalar degree certificate turns the strict-complement
Cauchy tail into the stated tolerance plus the unavoidable cutoff term. -/
theorem meshResolvedFeatureGoodEvent_strictHighComplement_hs_le_of_degreeCertificate
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W D tau tolerance : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (hn : n ≠ 0) (hW : 0 ≤ W) (htau : 0 ≤ tau)
    (hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r N energyBound W D)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
      n r N energyBound meshError W D M tolerance) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) tau))) ≤
      tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) :=
  (meshResolvedFeatureGoodEvent_strictHighComplement_hs_le
    N nodeBound energyBound biasBound meshError W D tau z hN hz hn hW htau hcertificate.1
    hresolution).trans (add_le_add_left hcertificate.2 _)

end

end MMNNTrain
