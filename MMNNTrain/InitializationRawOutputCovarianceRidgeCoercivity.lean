import MMNNTrain.InitializationRawOutputCovarianceRidgeResolvent

/-!
The elementary coercivity supplied by the positive ridge at a raw
initialization sample.  It is independent of, and much weaker than, the
missing covariance lower-ridge provider.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The raw normalized-output covariance ridge is bounded below by its scalar
ridge in quadratic form.  At a positive ridge this is literal coercivity;
it does not establish a positive lower bound for the unregularized covariance. -/
theorem rawInitializationOutputFeatureCovarianceRidgeShift_quadratic_lower
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (mu : ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    mu * ‖f‖ ^ 2 ≤
      inner ℝ (rawInitializationOutputFeatureCovarianceRidgeShift z mu f) f := by
  rw [rawInitializationOutputFeatureCovarianceRidgeShift, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  simpa only [add_comm] using
    le_add_of_nonneg_left
      (normalizedOutputFeatureCovariance_quadratic_nonneg
        (decodeInitialization z).1 (decodeInitialization z).2 f)

end

end MMNNTrain
