import MMNNTrain.Initialization.ProbabilityBounds.InitializationTailCalibratedStrictComplementGlobalTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaLogDegree

/-!
The canonical general-`δ` logarithmic degree transports the calibrated
outer-feature probability ledger to the strict-complement source tail.  The
result retains exactly the `2 δ` event-failure charge and the existing
dimension-free Markov charge; it selects no width or asymptotic rate.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The canonical direct-Taylor degree used by the general-`δ` global tail. -/
abbrev generalDeltaStrictTailDegree (n r : ℕ) (δ D tolerance : ℝ) : ℕ :=
  initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
    n r δ D tolerance

/-- At the canonical general-`δ` logarithmic direct-Taylor degree, the
strict-complement source tail is bounded by the calibrated-event failure
charge `2 δ` plus its dimension-free Markov charge. -/
theorem generalDelta_logDegree_strictComplement_globalMarkovTail
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ D tolerance tau : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hD : 0 < D)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau)
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ D tolerance) tau radius) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal
          ((1 / 3 : ℝ) *
            (tolerance + tau * Real.sqrt (((r + 1) *
              (generalDeltaStrictTailDegree n r δ D tolerance + 1) : ℕ) : ℝ)) ^ 2 /
              radius ^ 2) := by
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r δ D
  apply measure_initializationActualStrictComplementSourceTailEvent_le_of_tailCalibratedEvent_lower
    N δ tau radius (2 * δ)
  · simpa only [N] using
      initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_globalMarkovTail
        (M := generalDeltaStrictTailDegree n r δ D tolerance)
        (δ := δ) hn hD htau
        (by
          simpa only [
            InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate,
            generalDeltaStrictTailDegree,
            initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree,
            N
          ] using
            initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate_of_logDegree
              n r N
              (complexDiskLatticeEnergyThreshold n r (δ / 2))
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
                (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                  (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
                  (complexDiskLatticeEnergyThreshold n r (δ / 2))
                  (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
              D tolerance htolerance)
        hradius
  · simpa only [N] using
      (initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree
        n r hn hr hδ hδone hD tolerance htolerance).1

end

end MMNNTrain
