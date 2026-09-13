import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaLogDegree

/-!
The canonical radius-seven outer-feature event at a polynomial inverse-width
failure budget, using the existing general-`δ` certificate.

This is finite initialization-event bookkeeping only.  It does not assert a
manuscript exponent, mesh-growth estimate, covariance bound, or dynamics
conclusion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The inverse polynomial width failure budget `n⁻q`. -/
noncomputable def initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget
    (n q : ℕ) : ℝ :=
  ((n : ℝ) ^ q)⁻¹

theorem initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget_pos
    (n q : ℕ) (hn : n ≠ 0) :
    0 < initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q := by
  unfold initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget
  exact inv_pos.mpr (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _)

theorem initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget_le_one
    (n q : ℕ) (hn : n ≠ 0) :
    initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q ≤ 1 := by
  unfold initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))

/-- At nonzero widths, every inverse-polynomial failure budget, the canonical
mesh, and its named logarithmic direct-Taylor degree give probability at least
`1 - 2 n⁻q` and both certified source tail operator bounds. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_polynomialWidthFailureBudget_logDegree
    (n r q : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {D : ℝ} (hD : 0 < D) (tolerance : ℝ) (htolerance : 0 < tolerance) :
    1 - 2 * initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
              n r
              (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
              D)
            (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)) ∧
      ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
          n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
            D)
          (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q),
        ‖sourceInitialAmplitudeDirectTaylorEuclideanError
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
              n r
              (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
              D tolerance)‖ ≤ tolerance ∧
          ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)).comp
              (sourceDirectTaylorNullSingularProjection
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                  n r
                  (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
                  D tolerance))‖ ≤ tolerance := by
  exact initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree
    n r hn hr
    (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget_pos n q hn)
    (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget_le_one n q hn)
    hD tolerance htolerance

end

end MMNNTrain
