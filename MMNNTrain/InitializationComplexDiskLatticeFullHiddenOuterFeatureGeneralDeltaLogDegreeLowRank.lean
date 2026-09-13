import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaLogDegree
import MMNNTrain.InitializationDirectTaylorHighApproximationRank

/-!
The canonical general-failure-budget low-rank source approximation at the
already selected logarithmic direct-Taylor degree.

This is finite initialization-event and spectral bookkeeping only.  It has no
covariance, width-rate, or gradient-dynamics consequence.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- For nonzero widths and `0 < δ ≤ 1`, the canonical calibrated event has
probability at least `1 - 2δ`.  On that event, the actual source operator is
within `tolerance + τ` of its high direct-Taylor singular-sector
approximation, and that approximation has the degree-polynomial range-rank
budget. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree_lowRank
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ D tolerance τ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hD : 0 < D)
    (htolerance : 0 < tolerance) (hτ : 0 < τ) :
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
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z) -
            sourceInitialAmplitudeDirectTaylorHighApproximation
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                n r δ D tolerance)
              τ‖ ≤ tolerance + τ ∧
          Module.finrank ℝ
              (sourceInitialAmplitudeDirectTaylorHighApproximation
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                  n r δ D tolerance)
                τ).range ≤
            (r + 1) *
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                n r δ D tolerance + 1) := by
  obtain ⟨hprob, htail⟩ :=
    initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree
      n r hn hr hδ hδone hD tolerance htolerance
  refine ⟨hprob, ?_⟩
  intro z hz
  obtain ⟨herror, _⟩ := htail z hz
  constructor
  · exact
      opNorm_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorHighApproximation_le
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
          n r δ D tolerance)
        herror hτ
  · exact
      finrank_range_sourceInitialAmplitudeDirectTaylorHighApproximation_le
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
          n r δ D tolerance)
        hτ

end

end MMNNTrain
