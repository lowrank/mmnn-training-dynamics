import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
import MMNNTrain.InitializationDirectTaylorHighApproximationRank

/-!
The general-failure-budget low-rank source approximation at the explicit
mesh-resolved logarithmic direct-Taylor degree.

This is a finite initialization-event and spectral-bookkeeping interface.  Its
probability budgets remain hypotheses, and it makes no covariance or
gradient-dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- With the five explicit finite-union charges, the canonical mesh and its
named logarithmic degree give a `1 - 2δ` event.  On that event the actual
source map is within `tolerance + τ` of its high direct-Taylor sector, whose
range has the polynomial degree budget. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshChoice_logDegree_lowRank
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ D tolerance τ : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (htolerance : 0 < tolerance) (hτ : 0 < τ)
    (hnodeBudget : δ / 2 < 8 *
      ((complexDiskLatticeNodeTailCount r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r δ D)) : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) *
      (complexDiskLatticeMesh 7
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r δ D)).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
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
    initializationComplexDiskLatticeFullHiddenOuterFeature_tailCalibrated_meshChoice_logDegree
      n r hn hr hδ hD hnodeBudget henergyBudget hbiasBudget houtputBudget houterBudget
      tolerance htolerance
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
