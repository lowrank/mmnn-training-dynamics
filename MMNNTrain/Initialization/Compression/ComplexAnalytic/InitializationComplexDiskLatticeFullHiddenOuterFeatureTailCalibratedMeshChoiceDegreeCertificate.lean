import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshResolvedDegreeCertificate
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice

/-!
The calibrated outer-feature tail theorem accepts an abstract mesh-resolution
certificate.  Here that certificate is supplied by the canonical
ceiling-plus-one mesh.  The failure budget, finite-cardinality conditions,
and direct-Taylor degree certificate remain external hypotheses: this is a
substitution lemma, not a width-rate calibration.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The canonical mesh at the calibrated energy and outer-weight thresholds. -/
abbrev initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    (n r : ℕ) (δ D : ℝ) : ℕ :=
  initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice n r
    (complexDiskLatticeEnergyThreshold n r (δ / 2))
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ) D

/-- The canonical ceiling-plus-one mesh supplies the interpolation part of
the calibrated radius-seven outer-feature certificate. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshChoice_degreeCertificate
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
    (M : ℕ) (tolerance : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
        n r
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
        D M tolerance) :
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
            (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ tolerance ∧
          ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)).comp
              (sourceDirectTaylorNullSingularProjection
                (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤ tolerance := by
  apply
    initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshResolvedDegreeCertificate
      n r
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice n r δ D)
      hn hr
      (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos n r
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
        D)
      hδ hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget D M tolerance
  · exact initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution_of_choice
      n r (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
      D (Real.sqrt_nonneg _) hD
  · exact hcertificate

end

end MMNNTrain
