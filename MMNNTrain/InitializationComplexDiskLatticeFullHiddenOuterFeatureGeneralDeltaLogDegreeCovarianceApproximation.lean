import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaLogDegreeLowRank
import MMNNTrain.InitializationSourceOutputCovarianceApproximation

/-!
The high-probability finite-rank approximation of initialized output covariance
at the existing general-failure-budget direct-Taylor degree.  This does not
provide the lower spectral estimate required by the main theorem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- On the canonical general-failure-budget event, the raw initialized output
covariance is close to the high-sector output Gram and that Gram has the
established degree-polynomial rank. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree_covarianceApproximation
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
        ‖normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 -
            sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                n r δ D tolerance)
              τ‖ ≤
          2 * (tolerance + τ) + (tolerance + τ) ^ 2 ∧
          Module.finrank ℝ
              (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                  n r δ D tolerance)
                τ).range ≤
            (r + 1) *
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                n r δ D tolerance + 1) := by
  obtain ⟨hprob, htail⟩ :=
    initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree_lowRank
      n r hn hr hδ hδone hD htolerance hτ
  refine ⟨hprob, ?_⟩
  intro z hz
  obtain ⟨hsource, _⟩ := htail z hz
  constructor
  · rw [← sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance_of_initialization
      hn z]
    apply opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_sub_directTaylorHighCovariance_le
      hn (nonAmplitudeEnvironmentTuple n r z)
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
        n r δ D tolerance)
      τ (tolerance + τ)
    exact
      opNorm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_le
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
          n r δ D tolerance)
        τ (tolerance + τ)
        hsource
  · exact
      finrank_range_sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance_le
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
          n r δ D tolerance)
        hτ

end

end MMNNTrain
