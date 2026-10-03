import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree

/-!
The canonical radius-seven outer-feature event at the already named
logarithmic direct-Taylor degree, for every failure budget in `(0, 1]`.

This is finite initialization-event bookkeeping only.  It states neither a
width rate nor a covariance or gradient-dynamics conclusion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- Nonzero widths, `0 < δ ≤ 1`, and positive mesh and tail tolerances give
the canonical calibrated event with probability at least `1 - 2 δ`.  On that
event, both source direct-Taylor tail bounds hold at the existing named
logarithmic degree. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ D : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hD : 0 < D)
    (tolerance : ℝ) (htolerance : 0 < tolerance) :
    1 - 2 * δ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
              n r δ D)
            δ) ∧
      ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
          n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r δ D)
          δ,
        ‖sourceInitialAmplitudeDirectTaylorEuclideanError
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
              n r δ D tolerance)‖ ≤ tolerance ∧
          ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)).comp
              (sourceDirectTaylorNullSingularProjection
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                  n r δ D tolerance))‖ ≤ tolerance := by
  exact
    initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_degreeCertificate
      n r hn hr hδ hδone hD
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
        n r δ D tolerance)
      tolerance
      (by
        simpa only [InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate,
          initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree]
          using
            initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate_of_logDegree
              n r
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
              (complexDiskLatticeEnergyThreshold n r (δ / 2))
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
                (initializationComplexDiskLatticeFullHiddenEnvelope n 7
                  (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
                    n r δ D)
                  (complexDiskLatticeNodeThreshold r 7
                    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
                      n r δ D)
                    (δ / 2))
                  (complexDiskLatticeEnergyThreshold n r (δ / 2))
                  (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
              D tolerance htolerance)

end

end MMNNTrain
