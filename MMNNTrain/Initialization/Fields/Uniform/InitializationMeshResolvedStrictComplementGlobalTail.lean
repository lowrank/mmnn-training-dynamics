import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementSourceHSEventMeasurable
import MMNNTrain.Initialization.Fields.Uniform.InitializationMeshResolvedStrictComplementH10Tail

/-!
Global strict-complement source tail on the literal mesh-resolved event.

The mesh certificate supplies the actual environment Hilbert--Schmidt bound;
the measurable global transport then turns the fiber Markov estimate into an
initialization probability bound.  The first right-hand term is deliberately
left as the literal mesh-event failure measure, so a later rate module must
only calibrate that named quantity rather than repeat conditional-kernel
arguments.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal mesh-resolved Cauchy event controls the global initialized
strict-complement source tail by its own failure probability and the
dimension-free Hilbert--Schmidt Markov charge. -/
theorem measure_initializationActualStrictComplementSourceTailEvent_le_of_meshResolvedGoodEvent
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W D tau tolerance : ℝ)
    (hN : 0 < N) (hn : n ≠ 0) (hW : 0 ≤ W) (htau : 0 ≤ tau)
    (hresolution : InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r N energyBound W D)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
        n r N energyBound meshError W D M tolerance)
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r M tau radius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound meshError W)ᶜ +
        ENNReal.ofReal
          ((1 / 3 : ℝ) *
            (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) ^ 2 / radius ^ 2) := by
  apply measure_initializationActualStrictComplementSourceTailEvent_le_of_goodEvent
    hn tau (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) hradius
    (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
  · exact measurableSet_initializationActualStrictComplementSourceHSEvent n r M tau
      (tolerance + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ))
  · intro z hz
    exact meshResolvedFeatureGoodEvent_strictHighComplement_hs_le_of_degreeCertificate
      N nodeBound energyBound biasBound meshError W D tau tolerance z hN hz hn hW htau
      hresolution hcertificate

end

end MMNNTrain
