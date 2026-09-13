import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureGeneralDeltaLogDegreeCovarianceApproximation
import MMNNTrain.OuterCovarianceLowerPerturbation

/-!
The conditional lower-ridge handoff on the canonical general-failure-budget
initialization event.  It keeps the necessary lower bound for the high-sector
reference Gram as an explicit hypothesis.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- If the high-sector output Gram has a lower quadratic bound on the
canonical event, then the raw initialized covariance has the degraded lower
bound on that same event.  This does not prove the assumed reference bound. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree_covarianceLowerTransfer
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ D tolerance τ κ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hD : 0 < D)
    (htolerance : 0 < tolerance) (hτ : 0 < τ)
    (hlower : ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
        n r
        (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
          n r δ D)
        δ, ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
        κ * ‖f‖ ^ 2 ≤
          inner ℝ
            (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
                n r δ D tolerance)
              τ f) f) :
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
          δ, ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
        (κ - (2 * (tolerance + τ) + (tolerance + τ) ^ 2)) * ‖f‖ ^ 2 ≤
          inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 f) f := by
  obtain ⟨hprob, happrox⟩ :=
    initializationComplexDiskLatticeFullHiddenOuterFeature_generalDelta_logDegree_covarianceApproximation
      n r hn hr hδ hδone hD htolerance hτ
  refine ⟨hprob, ?_⟩
  intro z hz f
  obtain ⟨hperturb, _⟩ := happrox z hz
  apply quadratic_lower_bound_sub_opNorm
    (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
        n r δ D tolerance)
      τ)
    (normalizedOutputFeatureCovariance (decodeInitialization z).1
      (decodeInitialization z).2)
    κ (2 * (tolerance + τ) + (tolerance + τ) ^ 2) (hlower z hz) ?_ f
  rw [show sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
        n r δ D tolerance)
      τ - normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 =
      -(normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
            n r δ D tolerance)
          τ) by module, norm_neg]
  exact hperturb

end

end MMNNTrain
