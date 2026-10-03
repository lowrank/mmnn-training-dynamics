import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputContraction
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovarianceAtInitialization

/-!
The elementary operator-norm cap for initialized output covariance.  This is
an upper bound from the normalized output source map, not a lower ridge.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At nonzero width, the output covariance of every exposed non-amplitude
environment has operator norm at most one. -/
theorem opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_le_one
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ ≤ 1 := by
  let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  have hT : ‖T‖ ≤ 1 :=
    opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_le_one hn e
  calc
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ =
        ‖T.comp (ContinuousLinearMap.adjoint T)‖ := rfl
    _ ≤ ‖T‖ * ‖ContinuousLinearMap.adjoint T‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖T‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
      ring
    _ ≤ 1 := by nlinarith [norm_nonneg T]

/-- At nonzero width, the normalized output covariance of every raw
initialization sample has operator norm at most one. -/
theorem opNorm_normalizedOutputFeatureCovariance_le_one_of_initialization
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    ‖normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2‖ ≤ 1 := by
  rw [← sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance_of_initialization
    hn z]
  exact opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_le_one hn
    (nonAmplitudeEnvironmentTuple n r z)

end

end MMNNTrain
