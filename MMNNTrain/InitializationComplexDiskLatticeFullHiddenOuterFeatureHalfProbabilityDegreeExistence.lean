import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityDegreeCertificate

/-!
The fixed half-probability mesh certificate inherits the existing
fixed-parameter Cauchy degree existence result.  This is an existence result
only: it makes no rate or width-uniform assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- At nonzero widths and every positive tolerance, some direct-Taylor degree
gives the canonical radius-seven mesh event probability at least one half and
both stated source operator bounds. -/
theorem exists_initializationComplexDiskLatticeFullHiddenOuterFeature_halfProbability_degreeCertificate
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {D tolerance : ℝ}
    (hD : 0 < D) (htolerance : 0 < tolerance) :
    ∃ M : ℕ,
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
              (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ tolerance ∧
            ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
                (nonAmplitudeEnvironmentTuple n r z)).comp
                (sourceDirectTaylorNullSingularProjection
                  (nonAmplitudeEnvironmentTuple n r z) M)‖ ≤ tolerance := by
  obtain ⟨M, hcertificate⟩ :=
    exists_initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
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
        (1 / 4)) D tolerance htolerance
  exact ⟨M,
    initializationComplexDiskLatticeFullHiddenOuterFeature_halfProbability_degreeCertificate
      n r hn hr hD M tolerance hcertificate⟩

end

end MMNNTrain
