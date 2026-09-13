import MMNNTrain.InitializationOutputCovarianceRidgeResolvent
import MMNNTrain.TargetParametrixResolventTransfer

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

/-- The positive raw covariance ridge shift is self-adjoint.  This is the
operator-symmetry input for the later real-Hilbert resolvent-order argument,
not an unregularized covariance lower bound. -/
theorem rawInitializationOutputFeatureCovarianceRidgeShift_isSelfAdjoint
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (mu : ℝ) :
    IsSelfAdjoint (rawInitializationOutputFeatureCovarianceRidgeShift z mu) := by
  rw [rawInitializationOutputFeatureCovarianceRidgeShift,
    ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [map_add, map_smul, normalizedOutputFeatureCovariance_isSelfAdjoint,
    IsSelfAdjoint.adjoint_eq, ContinuousLinearMap.adjoint_id]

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

/-- The positive raw covariance ridge resolvent is self-adjoint. -/
theorem rawInitializationOutputFeatureCovarianceRidgeResolvent_isSelfAdjoint
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    IsSelfAdjoint (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u v
  have hresolve (f : Lp ℝ 2 normalizedIntervalMeasure) :
      rawInitializationOutputFeatureCovarianceRidgeShift z mu
        (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu f) = f := by
    have h := congrArg (fun S : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure => S f)
      (rawInitializationOutputFeatureCovarianceRidgeShift_mul_resolvent hn z hmu)
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  calc
    inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu u) v =
        inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu u)
          (rawInitializationOutputFeatureCovarianceRidgeShift z mu
            (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu v)) := by
          rw [hresolve v]
    _ = inner ℝ
          (rawInitializationOutputFeatureCovarianceRidgeShift z mu
            (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu u))
          (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu v) := by
      exact (rawInitializationOutputFeatureCovarianceRidgeShift_isSelfAdjoint z mu).isSymmetric _ _
        |>.symm
    _ = inner ℝ u (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu v) := by
      rw [hresolve u]

/-- The positive raw covariance ridge resolvent has nonnegative quadratic
form.  This regularized positivity does not imply a lower ridge for the raw
covariance itself. -/
theorem rawInitializationOutputFeatureCovarianceRidgeResolvent_quadratic_nonneg
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    0 ≤ inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu f) f := by
  let R := rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu
  have hresolve : rawInitializationOutputFeatureCovarianceRidgeShift z mu (R f) = f := by
    have h := congrArg (fun S : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure => S f)
      (rawInitializationOutputFeatureCovarianceRidgeShift_mul_resolvent hn z hmu)
    simpa only [R, mul_apply_eq_comp, one_apply_eq_self] using h
  have hshift_nonneg : 0 ≤ inner ℝ (rawInitializationOutputFeatureCovarianceRidgeShift z mu (R f))
      (R f) := by
    rw [rawInitializationOutputFeatureCovarianceRidgeShift, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact add_nonneg
      (normalizedOutputFeatureCovariance_quadratic_nonneg
        (decodeInitialization z).1 (decodeInitialization z).2 (R f))
      (mul_nonneg hmu.le (sq_nonneg _))
  calc
    0 ≤ inner ℝ (rawInitializationOutputFeatureCovarianceRidgeShift z mu (R f)) (R f) :=
      hshift_nonneg
    _ = inner ℝ f (R f) := by rw [hresolve]
    _ = inner ℝ (R f) f := real_inner_comm _ _

/-- The raw covariance ridge resolvent satisfies its sharp scalar ridge-energy
bound.  This is the standard regularized estimate used by a future
parametrix argument; it gives no estimate for the unregularized inverse. -/
theorem rawInitializationOutputFeatureCovarianceRidgeResolvent_quadratic_le_norm_sq
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    mu * inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu f) f ≤
      ‖f‖ ^ 2 := by
  let C := normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2
  let R := rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu
  let A := rawInitializationOutputFeatureCovarianceRidgeShift z mu
  have hresolve : A (R f) = f := by
    have h := congrArg (fun S : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure => S f)
      (rawInitializationOutputFeatureCovarianceRidgeShift_mul_resolvent hn z hmu)
    simpa only [A, R, mul_apply_eq_comp, one_apply_eq_self] using h
  have hC_nonneg : 0 ≤ inner ℝ (C (R f)) (R f) := by
    dsimp [C]
    exact normalizedOutputFeatureCovariance_quadratic_nonneg
      (decodeInitialization z).1 (decodeInitialization z).2 (R f)
  have hC_sq_nonneg : 0 ≤ inner ℝ (C (R f)) (C (R f)) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hdifference :
      inner ℝ (A (R f)) (A (R f)) - mu * inner ℝ (R f) (A (R f)) =
        inner ℝ (C (R f)) (C (R f)) + mu * inner ℝ (C (R f)) (R f) := by
    dsimp [A, C, rawInitializationOutputFeatureCovarianceRidgeShift]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (R f) (normalizedOutputFeatureCovariance
      (decodeInitialization z).1 (decodeInitialization z).2 (R f))]
    ring
  have hmain : mu * inner ℝ (R f) (A (R f)) ≤ inner ℝ (A (R f)) (A (R f)) := by
    nlinarith [hdifference, mul_nonneg hmu.le hC_nonneg]
  calc
    mu * inner ℝ (R f) f = mu * inner ℝ (R f) (A (R f)) := by rw [hresolve]
    _ ≤ inner ℝ (A (R f)) (A (R f)) := hmain
    _ = ‖f‖ ^ 2 := by rw [hresolve, real_inner_self_eq_norm_sq]

/-- The half-ridge normalization used by the target-parametrix interface is
an immediate consequence of the sharp raw-resolvent energy bound. -/
theorem rawInitializationOutputFeatureCovarianceRidgeResolvent_half_quadratic_le_norm_sq
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    (mu / 2) * inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu f) f ≤
      ‖f‖ ^ 2 := by
  calc
    (mu / 2) * inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu f) f ≤
        mu * inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu f) f :=
      mul_le_mul_of_nonneg_right (by linarith) <|
        rawInitializationOutputFeatureCovarianceRidgeResolvent_quadratic_nonneg hn z hmu f
    _ ≤ ‖f‖ ^ 2 :=
      rawInitializationOutputFeatureCovarianceRidgeResolvent_quadratic_le_norm_sq hn z hmu f

/-- The raw ridge resolvent contracts covariance-range energy.  Together
with the half-ridge estimate, this discharges the two operator-energy inputs
of the abstract parametrix-resolvent calculation. -/
theorem rawInitializationOutputFeatureCovarianceRidgeResolvent_covariance_range_le
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (h : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ
      (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu
        (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2 h))
      (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2 h) ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2 h) h := by
  let C := normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2
  let R := rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu
  let A := rawInitializationOutputFeatureCovarianceRidgeShift z mu
  have hright (f : Lp ℝ 2 normalizedIntervalMeasure) : A (R f) = f := by
    have h' := congrArg (fun S : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure => S f)
      (rawInitializationOutputFeatureCovarianceRidgeShift_mul_resolvent hn z hmu)
    simpa only [A, R, mul_apply_eq_comp, one_apply_eq_self] using h'
  have hleft (f : Lp ℝ 2 normalizedIntervalMeasure) : R (A f) = f := by
    dsimp [R]
    rw [rawInitializationOutputFeatureCovarianceRidgeResolvent_eq_unit_inv hn z hmu]
    have h' := congrArg (fun S : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure => S f)
      (rawInitializationOutputFeatureCovarianceRidgeShift_isUnit hn z hmu).val_inv_mul
    simpa only [mul_apply_eq_comp, one_apply_eq_self, ← Units.inv_eq_val_inv] using h'
  have hdecompose : C h = A h - mu • h := by
    change C h = C h + mu • h - mu • h
    rw [add_sub_cancel_right]
  have hRCh : R (C h) = h - mu • R h := by
    rw [hdecompose, map_sub, map_smul, hleft]
  have hcross : 0 ≤ inner ℝ (R h) (C h) := by
    calc
      inner ℝ (R h) (C h) = inner ℝ (R h) (A h - mu • h) := by rw [hdecompose]
      _ = inner ℝ (R h) (A h) - mu * inner ℝ (R h) h := by
        rw [inner_sub_right, real_inner_smul_right]
      _ = inner ℝ (A (R h)) h - mu * inner ℝ (R h) h := by
        change inner ℝ (R h) (rawInitializationOutputFeatureCovarianceRidgeShift z mu h) -
          mu * inner ℝ (R h) h =
          inner ℝ (rawInitializationOutputFeatureCovarianceRidgeShift z mu (R h)) h -
            mu * inner ℝ (R h) h
        apply congrArg (fun x : ℝ ↦ x - mu * inner ℝ (R h) h)
        exact ((rawInitializationOutputFeatureCovarianceRidgeShift_isSelfAdjoint z mu).isSymmetric
          (R h) h).symm
      _ = ‖h‖ ^ 2 - mu * inner ℝ (R h) h := by
        rw [hright, real_inner_self_eq_norm_sq]
      _ ≥ 0 := sub_nonneg.mpr
        (rawInitializationOutputFeatureCovarianceRidgeResolvent_quadratic_le_norm_sq hn z hmu h)
  calc
    inner ℝ (R (C h)) (C h) = inner ℝ (h - mu • R h) (C h) := by rw [hRCh]
    _ = inner ℝ h (C h) - mu * inner ℝ (R h) (C h) := by
      rw [inner_sub_left, real_inner_smul_left]
    _ ≤ inner ℝ h (C h) := sub_le_self _ (mul_nonneg hmu.le hcross)
    _ = inner ℝ (C h) h := real_inner_comm _ _

/-- The abstract parametrix-resolvent bound specialized to the concrete raw
output covariance.  All resolvent energy hypotheses are discharged by the
positive-ridge algebra; only the target reconstruction remains analytic. -/
theorem rawInitializationOutputFeatureCovarianceRidgeResolvent_quadratic_le_of_reconstruction
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (v h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : v =
      normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2 h +
        remainder) :
    mu * inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu v) v ≤
      2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  exact resolvent_quadratic_le_of_parametrix_norm
    (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2)
    (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu) hmu
    (rawInitializationOutputFeatureCovarianceRidgeResolvent_isSelfAdjoint hn z hmu)
    (rawInitializationOutputFeatureCovarianceRidgeResolvent_quadratic_nonneg hn z hmu)
    (rawInitializationOutputFeatureCovarianceRidgeResolvent_covariance_range_le hn z hmu)
    (rawInitializationOutputFeatureCovarianceRidgeResolvent_half_quadratic_le_norm_sq hn z hmu)
    v h remainder hreconstruct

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
