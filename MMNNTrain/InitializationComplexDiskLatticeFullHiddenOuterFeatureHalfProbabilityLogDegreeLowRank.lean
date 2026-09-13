import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
import MMNNTrain.InitializationDirectTaylorHighApproximationRank

/-!
The half-probability low-rank source approximation at the explicit logarithmic
direct-Taylor degree.

This packages a fixed-probability initialization event with deterministic
finite-dimensional spectral bookkeeping.  It makes no covariance, lower-bound,
or gradient-dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- At the canonical `δ = 1 / 4` event and its explicit logarithmic degree,
the actual source operator is within `2 * tolerance` of its high direct-Taylor
singular-sector approximation.  The approximation has the degree-polynomial
range-rank budget. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_halfProbability_logDegree_lowRank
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
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z) -
            sourceInitialAmplitudeDirectTaylorHighApproximation
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
                n r D tolerance)
              tolerance‖ ≤ 2 * tolerance ∧
          Module.finrank ℝ
              (sourceInitialAmplitudeDirectTaylorHighApproximation
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
                  n r D tolerance)
                tolerance).range ≤
            (r + 1) *
              (initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
                n r D tolerance + 1) := by
  obtain ⟨hprob, htail⟩ :=
    initializationComplexDiskLatticeFullHiddenOuterFeature_halfProbability_logDegree
      n r hn hr hD htolerance
  refine ⟨hprob, ?_⟩
  intro z hz
  obtain ⟨herror, _⟩ := htail z hz
  constructor
  · calc
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) -
          sourceInitialAmplitudeDirectTaylorHighApproximation
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
              n r D tolerance)
            tolerance‖ ≤ tolerance + tolerance :=
        opNorm_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorHighApproximation_le
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
            n r D tolerance)
          herror htolerance
      _ = 2 * tolerance := by ring
  · exact
      finrank_range_sourceInitialAmplitudeDirectTaylorHighApproximation_le
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureHalfProbabilityLogDegree
          n r D tolerance)
        htolerance

end

end MMNNTrain
