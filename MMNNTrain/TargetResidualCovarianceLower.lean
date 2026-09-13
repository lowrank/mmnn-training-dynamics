import MMNNTrain.InitializationOutputCovarianceNorm
import MMNNTrain.OperatorQuadraticNearbyVector
import MMNNTrain.TargetHighGramCovarianceTransfer
import MMNNTrain.TargetHighGramTraceUpper

/-!
The exact low-spectral-residual interface for initialized output covariance.
It combines the target-coordinate high-Gram reduction with the deterministic
nearby-vector loss, while leaving the residual-to-target distance unproved.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A target-space high-Gram lower form gives a lower bound for the actual
initialized covariance at any nearby residual vector. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_near_target_of_directTaylorHighTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {δ τ κ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      κ * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ) a))
    (f g : Lp ℝ 2 normalizedIntervalMeasure) (hg : g ∈ target.targetL2Subspace) :
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖g‖ ^ 2 -
        2 * ‖g‖ * ‖f - g‖ ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply quadratic_lower_of_nearby_vector
    (normalizedOutputFeatureCovariance (decodeInitialization z).1
      (decodeInitialization z).2)
    (normalizedOutputFeatureCovariance_isSelfAdjoint _ _)
    (normalizedOutputFeatureCovariance_quadratic_nonneg _ _)
    (opNorm_normalizedOutputFeatureCovariance_le_one_of_initialization hn z)
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) f g
  exact target.normalizedOutputFeatureCovariance_quadratic_lower_on_target_of_directTaylorHighTargetGram
    hn z M hδ hτ hmatrix g hg

/-- The preceding lower form specialized to the canonical orthogonal target
projection.  The displayed distance is the exact remaining low-spectral-
residual quantity; this theorem does not bound it. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_of_targetProjection_and_directTaylorHighTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {δ τ κ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      κ * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ) a))
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖target.targetL2StarProjection f‖ ^ 2 -
        2 * ‖target.targetL2StarProjection f‖ *
          ‖f - target.targetL2StarProjection f‖ ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply target.normalizedOutputFeatureCovariance_quadratic_lower_near_target_of_directTaylorHighTargetGram
    hn z M hδ hτ hmatrix f (target.targetL2StarProjection f)
  rw [← target.range_targetL2StarProjection]
  exact ⟨f, rfl⟩

/-- A uniform target-projection residual bound gives a uniform covariance lower
form on the supplied unit class, conditional on a nonnegative target coefficient. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_on_set_of_targetProjection_residual
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {δ τ κ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      κ * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ) a))
    (S : Set (Lp ℝ 2 normalizedIntervalMeasure)) (epsilon : ℝ) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤ κ - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ‖f - target.targetL2StarProjection f‖ ≤ epsilon) :
    ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * (1 - epsilon) ^ 2 - 2 * epsilon ≤
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 f) f := by
  intro f hfS hf
  have hbase :=
    normalizedOutputFeatureCovariance_quadratic_lower_of_targetProjection_and_directTaylorHighTargetGram
      target hn z M hδ hτ hmatrix f
  have hres := hresidual f hfS hf
  have hepsilon_nonneg : 0 ≤ epsilon := (norm_nonneg _).trans hres
  have hprojection_lower : 1 - epsilon ≤ ‖target.targetL2StarProjection f‖ := by
    have htriangle : ‖f‖ ≤ ‖f - target.targetL2StarProjection f‖ +
        ‖target.targetL2StarProjection f‖ := by
      calc
        ‖f‖ = ‖(f - target.targetL2StarProjection f) + target.targetL2StarProjection f‖ := by
          rw [sub_add_cancel]
        _ ≤ ‖f - target.targetL2StarProjection f‖ + ‖target.targetL2StarProjection f‖ :=
          norm_add_le _ _
    rw [hf] at htriangle
    linarith
  have hprojection_upper : ‖target.targetL2StarProjection f‖ ≤ 1 := by
    rw [← hf]
    exact target.norm_targetL2StarProjection_apply_le f
  have hprojection_sq : (1 - epsilon) ^ 2 ≤ ‖target.targetL2StarProjection f‖ ^ 2 :=
    (sq_le_sq₀ (by linarith) (norm_nonneg _)).mpr hprojection_lower
  have hcoefficient_sq :
      (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * (1 - epsilon) ^ 2 ≤
        (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖target.targetL2StarProjection f‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hprojection_sq hcoefficient
  have hcross : 2 * ‖target.targetL2StarProjection f‖ *
      ‖f - target.targetL2StarProjection f‖ ≤ 2 * epsilon := by
    calc
      2 * ‖target.targetL2StarProjection f‖ * ‖f - target.targetL2StarProjection f‖ ≤
          2 * ‖target.targetL2StarProjection f‖ * epsilon :=
        mul_le_mul_of_nonneg_left hres (mul_nonneg (by norm_num) (norm_nonneg _))
      _ ≤ 2 * 1 * epsilon :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprojection_upper (by norm_num))
          hepsilon_nonneg
      _ = 2 * epsilon := by ring
  linarith

/-- The target residual lower form with the high-Gram trace discharged by the
existing initialized-covariance norm estimate. -/
theorem normalizedOutputCovariance_lower_of_targetProjectionResidual_det
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {δ τ d : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ).det)
    (S : Set (Lp ℝ 2 normalizedIntervalMeasure)) (epsilon : ℝ) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ‖f - target.targetL2StarProjection f‖ ≤ epsilon) :
    ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2)) *
          (1 - epsilon) ^ 2 - 2 * epsilon ≤
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 f) f := by
  exact normalizedOutputFeatureCovariance_quadratic_lower_on_set_of_targetProjection_residual
    target hn z M hδ hτ
    (fun a => target.directTaylorHighTargetGram_quadratic_lower_of_det_lower_of_error
      hn (nonAmplitudeEnvironmentTuple n r z) M hδ hτ hd hdet a)
    S epsilon hepsilon hcoefficient hresidual

/-- The determinant-reduced target residual lower form specialized to a
nonzero high target Gram determinant. -/
theorem normalizedOutputCovariance_lower_of_targetProjectionResidual_nonzeroDet
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {δ τ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ)
    (hdet : (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ).det ≠ 0)
    (S : Set (Lp ℝ 2 normalizedIntervalMeasure)) (epsilon : ℝ) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ).det /
          ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ‖f - target.targetL2StarProjection f‖ ≤ epsilon) :
    ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ S → ‖f‖ = 1 →
      ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ).det /
          ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2)) *
          (1 - epsilon) ^ 2 - 2 * epsilon ≤
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 f) f := by
  exact normalizedOutputCovariance_lower_of_targetProjectionResidual_det
    target hn z M hδ hτ
    (target.directTaylorHighTargetGram_det_pos_of_ne_zero
      (nonAmplitudeEnvironmentTuple n r z) M τ hdet).le le_rfl
    S epsilon hepsilon hcoefficient hresidual

end RealTrigPolynomial

end

end MMNNTrain
