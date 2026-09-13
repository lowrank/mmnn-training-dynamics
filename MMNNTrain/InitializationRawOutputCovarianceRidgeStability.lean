import MMNNTrain.InitializationRawOutputCovarianceApproximation
import MMNNTrain.InitializationRawOutputCovarianceRidgeCoercivity

/-!
Regularized resolvent stability for the raw output covariance and its
direct-Taylor high-sector Gram.  This is deterministic positive-ridge
algebra; the covariance approximation remains an explicit hypothesis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The positive ridge shift of the raw high-sector direct-Taylor covariance
Gram. -/
def rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (τ mu : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ +
    mu • ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure)

/-- The exact positive-ridge resolvent of the raw high-sector direct-Taylor
covariance Gram. -/
noncomputable def rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (τ mu : ℝ)
    (hmu : 0 < mu) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  finiteRankCovarianceResolvent
    (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
      (nonAmplitudeEnvironmentTuple n r z) M τ) mu hmu

/-- A positive quadratic lower bound and an exact right inverse bound the
resolvent by the reciprocal ridge. -/
private theorem opNorm_le_inv_of_quadratic_lower_and_right_inverse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A R : E →L[ℝ] E) {mu : ℝ} (hmu : 0 < mu)
    (hquad : ∀ f : E, mu * ‖f‖ ^ 2 ≤ inner ℝ (A f) f)
    (hright : A * R = 1) :
    ‖R‖ ≤ mu⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hmu.le)
  intro f
  by_cases hzero : ‖R f‖ = 0
  · rw [hzero]
    exact mul_nonneg (inv_nonneg.mpr hmu.le) (norm_nonneg _)
  have hRpos : 0 < ‖R f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have hresolve : A (R f) = f := by
    have h := congrArg (fun S : E →L[ℝ] E => S f) hright
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  have hinner : inner ℝ (A (R f)) (R f) ≤ ‖f‖ * ‖R f‖ := by
    rw [hresolve]
    exact real_inner_le_norm _ _
  have hquadratic := (hquad (R f)).trans hinner
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hmu).mpr
  nlinarith

/-- The high-sector covariance ridge is bounded below by its scalar ridge in
quadratic form. -/
private theorem rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift_quadratic_lower
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (τ mu : ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    mu * ‖f‖ ^ 2 ≤
      inner ℝ (rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift
        z M τ mu f) f := by
  rw [rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnonneg : 0 ≤ inner ℝ
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
        (nonAmplitudeEnvironmentTuple n r z) M τ
        (ContinuousLinearMap.adjoint
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
            (nonAmplitudeEnvironmentTuple n r z) M τ) f)) f := by
    rw [← ContinuousLinearMap.adjoint_inner_right
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
        (nonAmplitudeEnvironmentTuple n r z) M τ)
      (ContinuousLinearMap.adjoint
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
          (nonAmplitudeEnvironmentTuple n r z) M τ) f) f,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  simpa only [rawInitializationOutputFeatureDirectTaylorHighCovariance,
    sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance,
    ContinuousLinearMap.comp_apply, add_comm] using
    le_add_of_nonneg_left hnonneg

/-- The raw high-sector ridge resolvent solves its exact shifted equation. -/
private theorem rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift_mul_resolvent
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (τ : ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift z M τ mu *
      rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
        z M τ mu hmu = 1 := by
  change (finiteRankCovarianceShift
    (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
      (nonAmplitudeEnvironmentTuple n r z) M τ) mu) *
    (finiteRankCovarianceShift_isUnit
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
        (nonAmplitudeEnvironmentTuple n r z) M τ) hmu).unit.inv = 1
  simpa only [← Units.inv_eq_val_inv] using
    (finiteRankCovarianceShift_isUnit
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
        (nonAmplitudeEnvironmentTuple n r z) M τ) hmu).mul_val_inv

/-- Each raw covariance ridge resolvent has reciprocal-ridge operator norm. -/
theorem opNorm_rawInitializationOutputFeatureCovarianceRidgeResolvent_le_inv
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    ‖rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu‖ ≤ mu⁻¹ := by
  apply opNorm_le_inv_of_quadratic_lower_and_right_inverse
    (rawInitializationOutputFeatureCovarianceRidgeShift z mu)
    (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu) hmu
  · exact rawInitializationOutputFeatureCovarianceRidgeShift_quadratic_lower z mu
  · exact rawInitializationOutputFeatureCovarianceRidgeShift_mul_resolvent hn z hmu

/-- Each raw high-sector covariance ridge resolvent has reciprocal-ridge
operator norm. -/
theorem opNorm_rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent_le_inv
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (τ : ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    ‖rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
      z M τ mu hmu‖ ≤ mu⁻¹ := by
  apply opNorm_le_inv_of_quadratic_lower_and_right_inverse
    (rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift z M τ mu)
    (rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
      z M τ mu hmu) hmu
  · exact rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift_quadratic_lower
      z M τ mu
  · exact rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift_mul_resolvent
      z M τ hmu

/-- The resolvent difference is the exact product of the two resolvents and
the covariance-ridge perturbation. -/
private theorem rawInitializationOutputFeatureCovarianceRidgeResolvent_sub_high_eq
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (τ : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu -
        rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
          z M τ mu hmu =
      rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu *
        (rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift z M τ mu -
          rawInitializationOutputFeatureCovarianceRidgeShift z mu) *
        rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
          z M τ mu hmu := by
  let A := rawInitializationOutputFeatureCovarianceRidgeShift z mu
  let B := rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift z M τ mu
  let RA := rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu
  let RB := rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
    z M τ mu hmu
  have hRA : RA * A = 1 := by
    rw [show RA = (rawInitializationOutputFeatureCovarianceRidgeShift_isUnit
      hn z hmu).unit.inv by
      exact rawInitializationOutputFeatureCovarianceRidgeResolvent_eq_unit_inv hn z hmu]
    simpa only [← Units.inv_eq_val_inv] using
      (rawInitializationOutputFeatureCovarianceRidgeShift_isUnit hn z hmu).val_inv_mul
  have hBR : B * RB = 1 := by
    exact rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift_mul_resolvent
      z M τ hmu
  change RA - RB = RA * (B - A) * RB
  calc
    RA - RB = RA * (B * RB) - (RA * A) * RB := by rw [hBR, hRA, mul_one, one_mul]
    _ = RA * (B - A) * RB := by noncomm_ring

/-- A covariance Gram approximation transfers to a positive-ridge resolvent
approximation with the standard reciprocal-ridge-squared loss. -/
theorem opNorm_rawInitializationOutputFeatureCovarianceRidgeResolvent_sub_high_le_of_error
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    {δ τ mu : ℝ} (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ) (hmu : 0 < mu) :
    ‖rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu -
        rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
          z M τ mu hmu‖ ≤
      mu⁻¹ * (2 * (δ + τ) + (δ + τ) ^ 2) * mu⁻¹ := by
  let A := rawInitializationOutputFeatureCovarianceRidgeShift z mu
  let B := rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift z M τ mu
  let RA := rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu
  let RB := rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
    z M τ mu hmu
  have hδnonneg : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hεnonneg : 0 ≤ 2 * (δ + τ) + (δ + τ) ^ 2 := by
    nlinarith [sq_nonneg (δ + τ)]
  have hshift : ‖B - A‖ ≤ 2 * (δ + τ) + (δ + τ) ^ 2 := by
    have hshift_eq : B - A =
        rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ -
          normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 := by
      dsimp [B, A, rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeShift,
        rawInitializationOutputFeatureCovarianceRidgeShift]
      module
    rw [hshift_eq]
    rw [norm_sub_rev]
    exact
      opNorm_normalizedOutputFeatureCovariance_sub_rawInitializationOutputFeatureDirectTaylorHighCovariance_le_of_error
        hn z M hδ hτ
  have hRA : ‖RA‖ ≤ mu⁻¹ := by
    exact opNorm_rawInitializationOutputFeatureCovarianceRidgeResolvent_le_inv hn z hmu
  have hRB : ‖RB‖ ≤ mu⁻¹ := by
    exact opNorm_rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent_le_inv
      z M τ hmu
  have hmiddle : ‖RA‖ * ‖B - A‖ ≤ mu⁻¹ * (2 * (δ + τ) + (δ + τ) ^ 2) := by
    exact mul_le_mul hRA hshift (norm_nonneg _) (inv_nonneg.mpr hmu.le)
  rw [rawInitializationOutputFeatureCovarianceRidgeResolvent_sub_high_eq hn z M τ hmu]
  change ‖RA * (B - A) * RB‖ ≤ _
  calc
    ‖RA * (B - A) * RB‖ ≤ ‖RA * (B - A)‖ * ‖RB‖ := norm_mul_le _ _
    _ ≤ (‖RA‖ * ‖B - A‖) * ‖RB‖ := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ (mu⁻¹ * (2 * (δ + τ) + (δ + τ) ^ 2)) * mu⁻¹ := by
      exact mul_le_mul hmiddle hRB (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hmu.le) hεnonneg)

end

end MMNNTrain
