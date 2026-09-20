import MMNNTrain.InitializationHalfProbabilityStrictComplementFiberMarkovTail
import MMNNTrain.InitializationTailCalibratedStrictComplementGlobalTail

/-!
The half-probability calibrated strict-complement source tail.

This is the first unconditional measure statement for the actual strict
complement source field.  It combines the existing half-probability mesh
ledger with the global conditional-kernel transport; its Markov charge remains
explicit and is later handled by the logarithmic scalar module.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- At the existing half-probability logarithmic degree, the actual
strict-complement source tail has the literal half-event failure charge plus
its dimension-free Hilbert--Schmidt Markov charge. -/
theorem halfProbability_logDegree_strictComplement_globalMarkovTail
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {D tolerance tau : ℝ}
    (hD : 0 < D) (htolerance : 0 < tolerance) (htau : 0 ≤ tau)
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (halfProbabilityStrictTailDegree n r D tolerance) tau radius) ≤
      ENNReal.ofReal (1 / 2 : ℝ) +
        ENNReal.ofReal
          ((1 / 3 : ℝ) *
            (tolerance + tau * Real.sqrt (((r + 1) *
              (halfProbabilityStrictTailDegree n r D tolerance + 1) : ℕ) : ℝ)) ^ 2 /
              radius ^ 2) := by
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r (1 / 4) D
  apply measure_initializationActualStrictComplementSourceTailEvent_le_of_tailCalibratedEvent_lower
    N (1 / 4) tau radius (1 / 2)
  · simpa only [halfProbabilityStrictTailDegree, N] using
      initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_globalMarkovTail
        (M := halfProbabilityStrictTailDegree n r D tolerance)
        (δ := 1 / 4) hn hD htau
        (by
          simpa only [
            InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate,
            halfProbabilityStrictTailDegree,
            initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree,
            N
          ]
            using
              initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate_of_logDegree
                n r N
                (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
                  n
                  N
                  (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                    (complexDiskLatticeNodeThreshold r 7 N ((1 / 4) / 2))
                    (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
                    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r (1 / 4)))
                  (1 / 4))
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r
                  (1 / 4))
                D tolerance htolerance)
        hradius
  · norm_num
    exact
      (initializationComplexDiskLatticeFullHiddenOuterFeature_halfProbability_logDegree
        n r hn hr hD htolerance).1

end

end MMNNTrain
