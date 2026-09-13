import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaLogDegreeCovarianceLowerTransfer
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudgetLogDegree

/-!
The conditional covariance lower-ridge handoff at a polynomial inverse-width
failure budget.  It is a specialization of the general-delta interface, not
a proof of the high-sector reference lower bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- At every polynomial inverse-width failure budget, an eventwise
high-sector lower form transfers to the initialized covariance on the
canonical event.  The high-sector lower form is an explicit hypothesis. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_polynomialWidthFailureBudget_logDegree_covarianceLowerTransfer
    (n r q : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {D tolerance τ κ : ℝ} (hD : 0 < D) (htolerance : 0 < tolerance) (hτ : 0 < τ)
    (hlower : ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
        n r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r
          (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
          D)
        (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q),
      ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
        κ * ‖f‖ ^ 2 ≤
          inner ℝ
            (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                n r
                (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
                D tolerance)
              τ f) f) :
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
        ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
          (κ - (2 * (tolerance + τ) + (tolerance + τ) ^ 2)) * ‖f‖ ^ 2 ≤
            inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
              (decodeInitialization z).2 f) f := by
  exact
    initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree_covarianceLowerTransfer
      n r hn hr
      (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget_pos n q hn)
      (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget_le_one n q hn)
      hD htolerance hτ hlower

end

end MMNNTrain
