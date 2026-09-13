import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree

/-!
The canonical inverse-width failure budget `δ = n⁻¹` specializes the
calibrated outer-feature event without further finite union-budget hypotheses.
The resulting assertion remains conditional only on the existing positive
mesh error and logarithmic direct-Taylor degree construction; it does not
address mesh cardinality, a manuscript rate, covariance, or dynamics.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The fixed first-order width failure budget `δ = n⁻¹`. -/
noncomputable def initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget
    (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹

theorem initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget_pos
    (n : ℕ) (hn : n ≠ 0) :
    0 < initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n := by
  unfold initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget
  exact inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)

theorem initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget_le_one
    (n : ℕ) (hn : n ≠ 0) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n ≤ 1 := by
  unfold initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)

/-- At nonzero widths, failure budget `n⁻¹`, the canonical mesh, and its
named logarithmic direct-Taylor degree give probability at least `1 - 2/n`
and both certified source tail operator bounds. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_widthFailureBudget_logDegree
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {D : ℝ} (hD : 0 < D) (tolerance : ℝ) (htolerance : 0 < tolerance) :
    1 - 2 * initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
              n r (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n) D)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n)) ∧
      ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
          n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n) D)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n),
        ‖sourceInitialAmplitudeDirectTaylorEuclideanError
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
              n r (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n)
              D tolerance)‖ ≤ tolerance ∧
          ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)).comp
              (sourceDirectTaylorNullSingularProjection
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                  n r (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n)
                  D tolerance))‖ ≤ tolerance := by
  apply initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_degreeCertificate
    n r hn hr
    (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget_pos n hn)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget_le_one n hn)
    hD
    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
      n r (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n) D tolerance)
    tolerance
  simpa only [InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaDegreeCertificate,
    initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree]
    using
      initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate_of_logDegree
        n r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n) D)
        (complexDiskLatticeEnergyThreshold n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n / 2))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n) D)
          (initializationComplexDiskLatticeFullHiddenEnvelope n 7
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
              n r (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n) D)
            (complexDiskLatticeNodeThreshold r 7
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
                n r (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n) D)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n / 2))
            (complexDiskLatticeEnergyThreshold n r
              (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n / 2))
            (initializationComplexDiskLatticeFullHiddenBiasThreshold n r
              (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n)))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureWidthFailureBudget n))
        D tolerance htolerance

end

end MMNNTrain
