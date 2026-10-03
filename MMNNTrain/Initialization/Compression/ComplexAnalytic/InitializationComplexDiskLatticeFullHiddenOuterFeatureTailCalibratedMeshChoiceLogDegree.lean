import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceDegreeCertificate
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree

/-!
The general failure-budget version of the canonical-mesh outer-feature tail
certificate at the explicit logarithmic direct-Taylor degree.  The finite
union-budget hypotheses are deliberately retained: this is only a degree
specialization, not a width-rate calibration.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The explicit logarithmic degree for the canonical mesh at failure budget
`δ`. -/
noncomputable def initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
    (n r : ℕ) (δ D tolerance : ℝ) : ℕ :=
  initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree n r
    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
    (complexDiskLatticeEnergyThreshold n r (δ / 2))
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
      (initializationComplexDiskLatticeFullHiddenEnvelope n 7
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
        (complexDiskLatticeNodeThreshold r 7
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
          (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
    D tolerance

/-- Given the five explicit finite union budgets, the canonical mesh has
probability at least `1 - 2 * δ` and both source tail bounds at its named
logarithmic degree. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshChoice_logDegree
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (hnodeBudget : δ / 2 < 8 *
      ((complexDiskLatticeNodeTailCount r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)) : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) *
      (complexDiskLatticeMesh 7
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ))
    (tolerance : ℝ) (htolerance : 0 < tolerance) :
    1 - 2 * δ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
            δ) ∧
      ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
          n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D) δ,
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
    initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshChoice_degreeCertificate
      n r hn hr hδ hD hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
        n r δ D tolerance)
      tolerance
      (by
        simpa only [initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree]
          using
            initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate_of_logDegree
              n r
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
              (complexDiskLatticeEnergyThreshold n r (δ / 2))
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
                (initializationComplexDiskLatticeFullHiddenEnvelope n 7
                  (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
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
