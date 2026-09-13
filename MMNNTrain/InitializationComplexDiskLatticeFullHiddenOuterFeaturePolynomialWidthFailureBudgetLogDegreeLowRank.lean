import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudgetLogDegree
import MMNNTrain.InitializationDirectTaylorHighApproximationRank

/-!
The polynomial inverse-width low-rank source approximation at the existing
logarithmic direct-Taylor degree.

This packages the tracked `δ = n⁻q` initialization event with deterministic
finite-dimensional spectral bookkeeping.  It makes no mesh-growth,
covariance, or gradient-dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- At nonzero widths, the canonical polynomial inverse-width failure-budget
event has probability at least `1 - 2 n⁻q`.  On that event, the actual source
map is within `tolerance + τ` of its high direct-Taylor singular-sector
approximation, whose range has the polynomial degree-rank budget. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_polynomialWidthFailureBudget_logDegree_lowRank
    (n r q : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {D tolerance τ : ℝ}
    (hD : 0 < D) (htolerance : 0 < tolerance) (hτ : 0 < τ) :
    1 - 2 * ((n : ℝ) ^ q)⁻¹ ≤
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
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z) -
            sourceInitialAmplitudeDirectTaylorHighApproximation
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                n r
                (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
                D tolerance)
              τ‖ ≤ tolerance + τ ∧
          Module.finrank ℝ
              (sourceInitialAmplitudeDirectTaylorHighApproximation
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                  n r
                  (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
                  D tolerance)
                τ).range ≤
            (r + 1) *
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                n r
                (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
                D tolerance + 1) := by
  obtain ⟨hprob, htail⟩ :=
    initializationComplexDiskLatticeFullHiddenOuterFeature_polynomialWidthFailureBudget_logDegree
      n r q hn hr hD tolerance htolerance
  refine ⟨?_, ?_⟩
  · simpa only [initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget]
      using hprob
  · intro z hz
    obtain ⟨herror, _⟩ := htail z hz
    constructor
    · exact
        opNorm_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorHighApproximation_le
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
            D tolerance)
          herror hτ
    · exact
        finrank_range_sourceInitialAmplitudeDirectTaylorHighApproximation_le
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
            n r
            (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
            D tolerance)
          hτ

end

end MMNNTrain
