import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovariance

/-!
The initialized output-feature covariance factors through the complementary
initialization environment: output amplitudes do not enter its feature
columns.  This is an exact representation statement, with no probability,
ridge, or dynamics consequence.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Passing an initialized sample to its canonical non-amplitude lift leaves
each output feature unchanged. -/
theorem outerFeature_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (k : Fin n) (x : ℝ) :
    outerFeature
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 k x =
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x := by
  rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
    (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)) k x,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift,
    initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]

/-- The normalized `L²` output-feature representatives are unchanged by the
canonical non-amplitude lift. -/
theorem outerFeatureL2_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (k : Fin n) :
    outerFeatureL2
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 k =
      outerFeatureL2 (decodeInitialization z).1 (decodeInitialization z).2 k := by
  rw [Lp.ext_iff]
  filter_upwards [outerFeatureL2_coeFn_ae
    (decodeInitialization (nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r z))).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r z))).2 k,
    outerFeatureL2_coeFn_ae (decodeInitialization z).1 (decodeInitialization z).2 k]
    with x hlift hsample
  rw [hlift, hsample, outerFeature_eq_nonAmplitudeEnvironmentLift]

/-- The normalized output-feature covariance at an initialization sample is
exactly the covariance at the canonical lift of its non-amplitude environment. -/
theorem normalizedOutputFeatureCovariance_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    normalizedOutputFeatureCovariance
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 =
      normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [normalizedOutputFeatureCovariance_apply_eq_outerFeatureL2,
    normalizedOutputFeatureCovariance_apply_eq_outerFeatureL2]
  simp_rw [outerFeatureL2_eq_nonAmplitudeEnvironmentLift]

end

end MMNNTrain
