import MMNNTrain.InitializationConstantModeCovariance
import MMNNTrain.InitializationOutputCovarianceNorm
import MMNNTrain.OperatorQuadraticNearbyVector
import MMNNTrain.TargetCenteredDiagonalParametrix

/-!
The scalar constant-mode covariance lower bound transported to a nearby raw
residual.  This is the rank-one replacement for the two-target Gram route.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A width-scaled lower bound in the constant covariance direction gives a
homogeneous covariance lower form at any residual relatively close to a
constant.  The closeness estimate remains a separate amplitude-field input. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_of_constantMode_relative
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (a lambda epsilon kappa : ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (hmode : (n : ℝ) * lambda ≤
      (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2)
    (hepsilon : 0 ≤ epsilon)
    (hrelative : ‖f - a • RealTrigPolynomial.oneL2‖ ≤
      epsilon * ‖a • RealTrigPolynomial.oneL2‖)
    (hkappa : 0 ≤ kappa)
    (hscale : kappa * (1 + epsilon) ^ 2 ≤ lambda - 2 * epsilon) :
    kappa * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  let C := normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2
  let g : Lp ℝ 2 normalizedIntervalMeasure := a • RealTrigPolynomial.oneL2
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmode' : lambda ≤ inner ℝ (C RealTrigPolynomial.oneL2)
      RealTrigPolynomial.oneL2 := by
    dsimp only [C] at hmode ⊢
    nlinarith
  have hrelative' : ‖f - g‖ ≤ epsilon * ‖g‖ := by
    simpa only [g] using hrelative
  have hone : ‖RealTrigPolynomial.oneL2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, RealTrigPolynomial.inner_oneL2_self_eq_one]
  have hbase : lambda * ‖g‖ ^ 2 ≤ inner ℝ (C g) g := by
    dsimp only [g]
    calc
      lambda * ‖a • RealTrigPolynomial.oneL2‖ ^ 2 = a ^ 2 * lambda := by
        rw [norm_smul, mul_pow, hone]
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      _ ≤ a ^ 2 * inner ℝ (C RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 :=
        mul_le_mul_of_nonneg_left hmode' (sq_nonneg a)
      _ = inner ℝ (C (a • RealTrigPolynomial.oneL2))
          (a • RealTrigPolynomial.oneL2) := by
        rw [map_smul, inner_smul_left, real_inner_smul_right,
          starRingEnd_apply, star_trivial]
        ring
  have hnear := quadratic_lower_of_nearby_vector C
    (normalizedOutputFeatureCovariance_isSelfAdjoint _ _)
    (normalizedOutputFeatureCovariance_quadratic_nonneg _ _)
    (opNorm_normalizedOutputFeatureCovariance_le_one_of_initialization hn z)
    lambda f g hbase
  have hnorm : ‖f‖ ≤ (1 + epsilon) * ‖g‖ := by
    calc
      ‖f‖ = ‖(f - g) + g‖ := by rw [sub_add_cancel]
      _ ≤ ‖f - g‖ + ‖g‖ := norm_add_le _ _
      _ ≤ epsilon * ‖g‖ + ‖g‖ := add_le_add hrelative' le_rfl
      _ = (1 + epsilon) * ‖g‖ := by ring
  have hnorm_sq : ‖f‖ ^ 2 ≤ (1 + epsilon) ^ 2 * ‖g‖ ^ 2 := by
    calc
      ‖f‖ ^ 2 ≤ ((1 + epsilon) * ‖g‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
      _ = (1 + epsilon) ^ 2 * ‖g‖ ^ 2 := by ring
  have hcross : 2 * ‖g‖ * ‖f - g‖ ≤ 2 * ‖g‖ * (epsilon * ‖g‖) := by
    exact mul_le_mul_of_nonneg_left hrelative'
      (mul_nonneg (by norm_num) (norm_nonneg _))
  change kappa * ‖f‖ ^ 2 ≤ inner ℝ (C f) f
  calc
    kappa * ‖f‖ ^ 2 ≤ kappa * ((1 + epsilon) ^ 2 * ‖g‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_sq hkappa
    _ = (kappa * (1 + epsilon) ^ 2) * ‖g‖ ^ 2 := by ring
    _ ≤ (lambda - 2 * epsilon) * ‖g‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ = lambda * ‖g‖ ^ 2 - 2 * ‖g‖ * (epsilon * ‖g‖) := by ring
    _ ≤ lambda * ‖g‖ ^ 2 - 2 * ‖g‖ * ‖f - g‖ := sub_le_sub_left hcross _
    _ ≤ inner ℝ (C f) f := hnear

end

end MMNNTrain
