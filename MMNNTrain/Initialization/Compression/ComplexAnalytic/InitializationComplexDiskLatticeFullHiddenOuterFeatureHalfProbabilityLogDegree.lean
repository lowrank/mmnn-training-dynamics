import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityDegreeCertificate
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree

/-!
The fixed half-probability radius-seven event at the explicitly selected
scalar logarithmic degree.  This only specializes existing finite failure
budgets; it asserts no width-uniform probability or degree rate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The scalar logarithmic degree for the canonical `δ = 1 / 4` radius-seven
mesh event. -/
noncomputable def initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
    (n r : ℕ) (D tolerance : ℝ) : ℕ :=
  initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
    n r
    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
      n r (1 / 4) D)
    (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r (1 / 4) D)
      (initializationComplexDiskLatticeFullHiddenEnvelope n 7
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r (1 / 4) D)
        (complexDiskLatticeNodeThreshold r 7
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r (1 / 4) D)
          ((1 / 4) / 2))
        (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r (1 / 4)))
      (1 / 4))
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r
      (1 / 4))
    D tolerance

/-- At nonzero widths and positive tolerance, the canonical radius-seven
event has probability at least one half and both source operator tail bounds
at its explicit scalar logarithmic degree. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_halfProbability_logDegree
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {D tolerance : ℝ}
    (hD : 0 < D) (htolerance : 0 < tolerance) :
    (1 / 2 : ℝ) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
              n r (1 / 4) D)
            (1 / 4)) ∧
      ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
          n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r (1 / 4) D)
          (1 / 4),
        ‖sourceInitialAmplitudeDirectTaylorEuclideanError
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
              n r D tolerance)‖ ≤ tolerance ∧
          ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)).comp
              (sourceDirectTaylorNullSingularProjection
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
                  n r D tolerance))‖ ≤ tolerance := by
  exact
    initializationComplexDiskLatticeFullHiddenOuterFeature_halfProbability_degreeCertificate
      n r hn hr hD
      (initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
        n r D tolerance)
      tolerance
      (by
        simpa only [initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree]
          using
            initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate_of_logDegree
              n r
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
                n r (1 / 4) D)
              (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
                  n r (1 / 4) D)
                (initializationComplexDiskLatticeFullHiddenEnvelope n 7
                  (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
                    n r (1 / 4) D)
                  (complexDiskLatticeNodeThreshold r 7
                    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
                      n r (1 / 4) D)
                    ((1 / 4) / 2))
                  (complexDiskLatticeEnergyThreshold n r ((1 / 4) / 2))
                  (initializationComplexDiskLatticeFullHiddenBiasThreshold n r (1 / 4)))
                (1 / 4))
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r
                (1 / 4))
              D tolerance htolerance)

end

end MMNNTrain
