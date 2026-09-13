import MMNNTrain.InitializationRawOutputCovarianceRidgeResolvent
import MMNNTrain.InitializationRawOutputCovarianceRidgeStability
import MMNNTrain.FiniteRankCovarianceRidgeEnergy
import MMNNTrain.OuterCovariancePL
import MMNNTrain.RealHilbertRidgeOrder

/-!
The positive-ridge resolvent of the full normalized tangent operator at a
decoded initialization coordinate.  The output covariance is a literal
positive block of this operator, so its ridge resolvent dominates the full
tangent ridge resolvent in quadratic form.  This is deterministic operator
algebra; it supplies neither the manuscript's spectral cutoff nor an
adaptive-field estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The positive ridge shift of the full normalized `L²` tangent operator at
a decoded coordinate. -/
def rawInitializationNormalizedL2TangentRidgeShift {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (mu : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  normalizedL2TangentOperator (decodeInitialization z).1 (decodeInitialization z).2 +
    mu • ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure)

/-- A positive ridge makes the full normalized tangent shift invertible, even
when the tangent operator itself has a finite-dimensional range. -/
theorem rawInitializationNormalizedL2TangentRidgeShift_isUnit
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (rawInitializationNormalizedL2TangentRidgeShift z mu) := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨mu, hmu.le⟩) hmu
  intro f
  change ‖f‖ ^ 2 * mu ≤
    ‖inner ℝ (rawInitializationNormalizedL2TangentRidgeShift z mu f) f‖
  rw [rawInitializationNormalizedL2TangentRidgeShift, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg]
  · calc
      ‖f‖ ^ 2 * mu = mu * ‖f‖ ^ 2 := by ring
      _ ≤ inner ℝ (normalizedL2TangentOperator (decodeInitialization z).1
          (decodeInitialization z).2 f) f + mu * ‖f‖ ^ 2 :=
        le_add_of_nonneg_left
          (normalizedL2TangentOperator_quadratic_nonneg
            (decodeInitialization z).1 (decodeInitialization z).2 f)
  · exact add_nonneg
      (normalizedL2TangentOperator_quadratic_nonneg
        (decodeInitialization z).1 (decodeInitialization z).2 f)
      (mul_nonneg hmu.le (sq_nonneg _))

/-- The exact full-tangent positive-ridge resolvent. -/
noncomputable def rawInitializationNormalizedL2TangentRidgeResolvent
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (mu : ℝ) (hmu : 0 < mu) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (rawInitializationNormalizedL2TangentRidgeShift_isUnit z hmu).unit.inv

/-- The full tangent resolvent solves its positive shifted equation. -/
theorem rawInitializationNormalizedL2TangentRidgeShift_mul_resolvent
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu) :
    rawInitializationNormalizedL2TangentRidgeShift z mu *
      rawInitializationNormalizedL2TangentRidgeResolvent z mu hmu = 1 := by
  change rawInitializationNormalizedL2TangentRidgeShift z mu *
    (rawInitializationNormalizedL2TangentRidgeShift_isUnit z hmu).unit.inv = 1
  simpa only [← Units.inv_eq_val_inv] using
    (rawInitializationNormalizedL2TangentRidgeShift_isUnit z hmu).mul_val_inv

/-- Since the output covariance is a positive tangent block, the full-tangent
ridge resolvent is no larger than the output-covariance ridge resolvent in
quadratic form.  This is the exact noncommutative resolvent-order step needed
before a low-spectral cutoff can be controlled. -/
theorem rawInitializationNormalizedL2TangentRidgeResolvent_quadratic_le_output
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (rawInitializationNormalizedL2TangentRidgeResolvent z mu hmu f) f ≤
      inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu f) f := by
  exact inner_rightInverse_le_of_quadratic_order
    (rawInitializationOutputFeatureCovarianceRidgeShift z mu)
    (rawInitializationNormalizedL2TangentRidgeShift z mu)
    (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu)
    (rawInitializationNormalizedL2TangentRidgeResolvent z mu hmu)
    (rawInitializationOutputFeatureCovarianceRidgeShift_isSelfAdjoint z mu)
    (by
      intro u
      rw [rawInitializationOutputFeatureCovarianceRidgeShift, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact add_nonneg
        (normalizedOutputFeatureCovariance_quadratic_nonneg
          (decodeInitialization z).1 (decodeInitialization z).2 u)
        (mul_nonneg hmu.le (sq_nonneg _)))
    (by
      intro u
      simp only [rawInitializationOutputFeatureCovarianceRidgeShift,
        rawInitializationNormalizedL2TangentRidgeShift, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      linarith [normalizedOutputFeatureCovariance_quadratic_le_normalizedL2TangentOperator
        (decodeInitialization z).1 (decodeInitialization z).2 u])
    (rawInitializationOutputFeatureCovarianceRidgeShift_mul_resolvent hn z hmu)
    (rawInitializationNormalizedL2TangentRidgeShift_mul_resolvent z hmu) f

/-- A target reconstruction through the initialized output covariance also
bounds the full-tangent ridge-resolvent energy.  All deterministic resolvent
order inputs are now discharged; constructing the reconstruction and bounding
its remainder remain the analytic parametrix gap. -/
theorem rawInitializationNormalizedL2TangentRidgeResolvent_quadratic_le_of_reconstruction
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (v h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : v =
      normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2 h +
        remainder) :
    mu * inner ℝ (rawInitializationNormalizedL2TangentRidgeResolvent z mu hmu v) v ≤
      2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  calc
    mu * inner ℝ (rawInitializationNormalizedL2TangentRidgeResolvent z mu hmu v) v ≤
        mu * inner ℝ
          (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu v) v :=
      mul_le_mul_of_nonneg_left
        (rawInitializationNormalizedL2TangentRidgeResolvent_quadratic_le_output hn z hmu v)
        hmu.le
    _ ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 :=
      rawInitializationOutputFeatureCovarianceRidgeResolvent_quadratic_le_of_reconstruction
        hn z hmu v h remainder hreconstruct

/-- Under the existing direct-Taylor covariance approximation at half-ridge
accuracy, the full tangent resolvent is bounded by the high-sector covariance
resolvent.  This combines the literal output block with the noncommutative
ridge-order comparison; it still does not define the manuscript's cutoff or
prove a target reconstruction for the high-sector covariance. -/
theorem rawInitializationNormalizedL2TangentRidgeResolvent_quadratic_le_high_of_error
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    {δ τ mu : ℝ} (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ) (hmu : 0 < mu)
    (hsmall : 2 * (δ + τ) + (δ + τ) ^ 2 ≤ mu / 2)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (rawInitializationNormalizedL2TangentRidgeResolvent z mu hmu f) f ≤
      inner ℝ
        (rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
          z M τ (mu / 2) (by linarith) f) f := by
  calc
    inner ℝ (rawInitializationNormalizedL2TangentRidgeResolvent z mu hmu f) f ≤
        inner ℝ (rawInitializationOutputFeatureCovarianceRidgeResolvent hn z mu hmu f) f :=
      rawInitializationNormalizedL2TangentRidgeResolvent_quadratic_le_output hn z hmu f
    _ ≤ inner ℝ
        (rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
          z M τ (mu / 2) (by linarith) f) f :=
      rawInitializationOutputFeatureCovarianceRidgeResolvent_quadratic_le_high_of_error
        hn z M hδ hτ hmu hsmall f

/-- A supplied reconstruction through the high direct-Taylor covariance now
controls the full normalized tangent resolvent.  The deterministic covariance
comparison and all finite-rank resolvent-energy hypotheses are discharged;
the reconstruction and its remainder bound are the remaining analytic input. -/
theorem rawInitializationNormalizedL2TangentRidgeResolvent_quadratic_le_of_directTaylorHigh_reconstruction
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    {δ τ mu : ℝ} (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ) (hmu : 0 < mu)
    (hsmall : 2 * (δ + τ) + (δ + τ) ^ 2 ≤ mu / 2)
    (v h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : v =
      rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ h + remainder) :
    mu * inner ℝ (rawInitializationNormalizedL2TangentRidgeResolvent z mu hmu v) v ≤
      2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  let T := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation
    (nonAmplitudeEnvironmentTuple n r z) M τ
  have hhalf : 0 < mu / 2 := by linarith
  calc
    mu * inner ℝ (rawInitializationNormalizedL2TangentRidgeResolvent z mu hmu v) v ≤
        mu * inner ℝ
          (rawInitializationOutputFeatureDirectTaylorHighCovarianceRidgeResolvent
            z M τ (mu / 2) hhalf v) v :=
      mul_le_mul_of_nonneg_left
        (rawInitializationNormalizedL2TangentRidgeResolvent_quadratic_le_high_of_error
          hn z M hδ hτ hmu hsmall v)
        hmu.le
    _ ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
      change mu * inner ℝ (finiteRankCovarianceResolvent T (mu / 2) hhalf v) v ≤ _
      apply finiteRankCovarianceHalfRidgeResolvent_quadratic_le_of_reconstruction
        T hmu v h remainder
      simpa only [T, rawInitializationOutputFeatureDirectTaylorHighCovariance,
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance,
        ContinuousLinearMap.comp_apply] using hreconstruct

end

end MMNNTrain
