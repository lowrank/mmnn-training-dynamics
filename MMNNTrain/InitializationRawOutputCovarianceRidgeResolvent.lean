import MMNNTrain.InitializationOutputCovarianceRidgeResolvent

/-!
The exact positive-ridge resolvent of the normalized output covariance at a
raw initialization sample.  This transports the finite source-Gram Woodbury
formula through the exact initialization covariance identity; it supplies no
covariance lower bound or entry-shell estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The positive ridge shift of the normalized output covariance at a raw
initialization sample. -/
def rawInitializationOutputFeatureCovarianceRidgeShift {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (mu : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  normalizedOutputFeatureCovariance (decodeInitialization z).1
    (decodeInitialization z).2 +
      mu • ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure)

/-- At nonzero width, the raw covariance ridge shift is the source-map ridge
shift of the complementary initialization environment. -/
theorem rawInitializationOutputFeatureCovarianceRidgeShift_eq_source
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (mu : ℝ) :
    rawInitializationOutputFeatureCovarianceRidgeShift z mu =
      sourceInitialAmplitudeOutputL2HilbertEuclideanCovarianceRidgeShift
        (nonAmplitudeEnvironmentTuple n r z) mu := by
  symm
  exact sourceInitialAmplitudeOutputL2HilbertEuclideanCovarianceRidgeShift_eq_initialized
    hn z mu

/-- A positive raw covariance ridge at nonzero width is invertible. -/
theorem rawInitializationOutputFeatureCovarianceRidgeShift_isUnit
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (rawInitializationOutputFeatureCovarianceRidgeShift z mu) := by
  rw [rawInitializationOutputFeatureCovarianceRidgeShift_eq_source hn z]
  exact sourceInitialAmplitudeOutputL2HilbertEuclideanCovarianceRidgeShift_isUnit
    (nonAmplitudeEnvironmentTuple n r z) hmu

/-- The positive raw normalized-output covariance resolvent, transported from
the complementary finite source map. -/
noncomputable def rawInitializationOutputFeatureCovarianceRidgeResolvent
    {n r : ℕ} (_hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (mu : ℝ) (hmu : 0 < mu) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  sourceInitialAmplitudeOutputL2HilbertEuclideanCovarianceRidgeResolvent
    (nonAmplitudeEnvironmentTuple n r z) mu hmu

/-- The transported raw resolvent is a right inverse of the positive raw
covariance ridge. -/
theorem rawInitializationOutputFeatureCovarianceRidgeShift_mul_resolvent
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    rawInitializationOutputFeatureCovarianceRidgeShift z mu *
      rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu = 1 := by
  rw [rawInitializationOutputFeatureCovarianceRidgeShift_eq_source hn z]
  change sourceInitialAmplitudeOutputL2HilbertEuclideanCovarianceRidgeShift
      (nonAmplitudeEnvironmentTuple n r z) mu *
      (sourceInitialAmplitudeOutputL2HilbertEuclideanCovarianceRidgeShift_isUnit
        (nonAmplitudeEnvironmentTuple n r z) hmu).unit.inv = 1
  simpa only [← Units.inv_eq_val_inv] using
    (sourceInitialAmplitudeOutputL2HilbertEuclideanCovarianceRidgeShift_isUnit
      (nonAmplitudeEnvironmentTuple n r z) hmu).mul_val_inv

/-- The transported raw resolvent is the actual inverse selected by positive
ridge invertibility. -/
theorem rawInitializationOutputFeatureCovarianceRidgeResolvent_eq_unit_inv
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu =
      (rawInitializationOutputFeatureCovarianceRidgeShift_isUnit hn z hmu).unit.inv := by
  have hleft :
      (rawInitializationOutputFeatureCovarianceRidgeShift_isUnit hn z hmu).unit.inv *
        rawInitializationOutputFeatureCovarianceRidgeShift z mu = 1 := by
    simpa only [← Units.inv_eq_val_inv] using
      (rawInitializationOutputFeatureCovarianceRidgeShift_isUnit hn z hmu).val_inv_mul
  have hright :=
    rawInitializationOutputFeatureCovarianceRidgeShift_mul_resolvent hn z hmu
  calc
    rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu =
        1 * rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu :=
      (one_mul _).symm
    _ = ((rawInitializationOutputFeatureCovarianceRidgeShift_isUnit hn z hmu).unit.inv *
        rawInitializationOutputFeatureCovarianceRidgeShift z mu) *
        rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu := by rw [hleft]
    _ = (rawInitializationOutputFeatureCovarianceRidgeShift_isUnit hn z hmu).unit.inv *
        (rawInitializationOutputFeatureCovarianceRidgeShift z mu *
          rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu) := by
      rw [mul_assoc]
    _ = (rawInitializationOutputFeatureCovarianceRidgeShift_isUnit hn z hmu).unit.inv := by
      rw [hright, mul_one]

/-- Exact Woodbury identity for the positive normalized-output covariance
ridge at a raw initialization sample. -/
theorem rawInitializationOutputFeatureCovarianceRidgeResolvent_eq_Woodbury
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu =
      sourceInitialAmplitudeOutputL2HilbertEuclideanCovarianceRidgeWoodbury
        (nonAmplitudeEnvironmentTuple n r z) mu hmu := by
  unfold rawInitializationOutputFeatureCovarianceRidgeResolvent
  exact sourceInitialAmplitudeOutputL2HilbertEuclideanCovarianceRidgeResolvent_eq_Woodbury
    (nonAmplitudeEnvironmentTuple n r z) hmu

end

end MMNNTrain
