import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementSourceFiberMarkovTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationMeshResolvedStrictComplementH10Tail

/-!
The mesh-resolved deterministic strict-complement tail feeds directly into the
actual conditional Gaussian fiber kernel.  The resulting quadratic Markov
tail is dimension-free, though this module makes no rate calibration claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- On the mesh-resolved coordinatewise Cauchy event, every actual
environment/high-amplitude fiber has the dimension-free strict-complement
source Markov tail corresponding to the degree certificate and cutoff. -/
theorem meshResolvedFeatureGoodEvent_strictComplement_fiberMarkovTail
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W D tau tolerance : ℝ)
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (hn : n ≠ 0) (hW : 0 ≤ W) (htau : 0 ≤ tau)
    (hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r N energyBound W D)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
      n r N energyBound meshError W D M tolerance)
    {radius : ℝ} (hradius : 0 < radius) :
    initializationActualStrictEnvironmentHighComplementKernel n r M tau
      (nonAmplitudeEnvironmentTuple n r z, high)
      {u | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) u‖} ≤
      ENNReal.ofReal
        ((1 / 3 : ℝ) *
          (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) ^ 2 / radius ^ 2) := by
  exact initialization_actualStrictComplementSource_fiber_markov_tail_of_hs
    hn (nonAmplitudeEnvironmentTuple n r z) high tau
    (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) hradius
    (meshResolvedFeatureGoodEvent_strictHighComplement_hs_le_of_degreeCertificate
      N nodeBound energyBound biasBound meshError W D tau tolerance z hN hz hn hW htau
      hresolution hcertificate)

end

end MMNNTrain
