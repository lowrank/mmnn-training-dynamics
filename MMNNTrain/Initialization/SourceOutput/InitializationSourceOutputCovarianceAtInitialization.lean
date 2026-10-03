import MMNNTrain.Initialization.Covariance.InitializationOutputCovarianceNonAmplitudeInvariance

/-!
The exact identification of the output-coordinate source covariance with the
normalized output-feature covariance at a raw initialization sample.  This is
only a representation transport; it asserts no approximation, lower ridge,
or dynamical property.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At nonzero width, the output-coordinate source covariance exposed by an
initialization sample's complementary environment is exactly that sample's
normalized output-feature covariance. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance_of_initialization
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance
        (nonAmplitudeEnvironmentTuple n r z) =
      normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 := by
  calc
    sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance
        (nonAmplitudeEnvironmentTuple n r z) =
        normalizedOutputFeatureCovariance
          (decodeInitialization (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r z))).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r z))).2 :=
      sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance
        hn (nonAmplitudeEnvironmentTuple n r z)
    _ = normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 :=
      normalizedOutputFeatureCovariance_eq_nonAmplitudeEnvironmentLift z

end

end MMNNTrain
