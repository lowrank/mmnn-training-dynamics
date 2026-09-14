import MMNNTrain.OperatorQuadraticNearbyVector
import MMNNTrain.OuterCovariancePL
import MMNNTrain.TargetDirectTaylorCompressionGram
import MMNNTrain.InitializationOutputCovarianceNorm
import MMNNTrain.TargetDirectTaylorCompressionTraceUpper

/-!
The residual-local covariance interface for the uncut finite direct-Taylor
compression.  It turns its literal target Gram certificate into the same
relative target-projection lower form used by the PL and stopped-ball layers,
without passing through a spectral cutoff.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A raw direct-Taylor target-Gram lower form transfers from a target vector
to any nearby residual through the actual initialized covariance. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_near_target_ofRawTaylor
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta kappa : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      kappa * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M) a))
    (f g : Lp ℝ 2 normalizedIntervalMeasure) (hg : g ∈ target.targetL2Subspace) :
    (kappa - (2 * delta + delta ^ 2)) * ‖g‖ ^ 2 - 2 * ‖g‖ * ‖f - g‖ ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply quadratic_lower_of_nearby_vector
    (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2)
    (normalizedOutputFeatureCovariance_isSelfAdjoint _ _)
    (normalizedOutputFeatureCovariance_quadratic_nonneg _ _)
    (opNorm_normalizedOutputFeatureCovariance_le_one_of_initialization hn z)
    (kappa - (2 * delta + delta ^ 2)) f g
  exact target.normalizedOutputFeatureCovariance_lower_of_directTaylorCompressionTargetGram
    hn z M hdelta hmatrix g hg

/-- A raw direct-Taylor target-Gram lower form gives a homogeneous covariance
lower bound at every residual with a relative target-projection error. -/
theorem normalizedOutputCovariance_lower_of_targetProjection_relativeResidual_viaRawTaylor
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta kappa : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      kappa * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M) a))
    (f : Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤ kappa - (2 * delta + delta ^ 2))
    (hresidual : ‖f - target.targetL2StarProjection f‖ ≤ epsilon * ‖f‖) :
    (kappa - (2 * delta + delta ^ 2)) * (1 - epsilon) ^ 2 * ‖f‖ ^ 2 -
        2 * epsilon * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  have hbase := target.normalizedOutputFeatureCovariance_quadratic_lower_near_target_ofRawTaylor
      hn z M hdelta hmatrix f (target.targetL2StarProjection f) (by
        rw [← target.range_targetL2StarProjection]
        exact ⟨f, rfl⟩)
  have hprojection_lower : (1 - epsilon) * ‖f‖ ≤ ‖target.targetL2StarProjection f‖ := by
    have htriangle : ‖f‖ ≤ ‖f - target.targetL2StarProjection f‖ +
        ‖target.targetL2StarProjection f‖ := by
      calc
        ‖f‖ = ‖(f - target.targetL2StarProjection f) + target.targetL2StarProjection f‖ := by
          rw [sub_add_cancel]
        _ ≤ ‖f - target.targetL2StarProjection f‖ + ‖target.targetL2StarProjection f‖ :=
          norm_add_le _ _
    linarith
  have hprojection_upper : ‖target.targetL2StarProjection f‖ ≤ ‖f‖ :=
    target.norm_targetL2StarProjection_apply_le f
  have hprojection_sq : (1 - epsilon) ^ 2 * ‖f‖ ^ 2 ≤
      ‖target.targetL2StarProjection f‖ ^ 2 := by
    calc
      (1 - epsilon) ^ 2 * ‖f‖ ^ 2 = ((1 - epsilon) * ‖f‖) ^ 2 := by ring
      _ ≤ ‖target.targetL2StarProjection f‖ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mpr
          hprojection_lower
  have hcoefficient_sq :
      (kappa - (2 * delta + delta ^ 2)) * ((1 - epsilon) ^ 2 * ‖f‖ ^ 2) ≤
        (kappa - (2 * delta + delta ^ 2)) *
          ‖target.targetL2StarProjection f‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hprojection_sq hcoefficient
  have hcross : 2 * ‖target.targetL2StarProjection f‖ *
      ‖f - target.targetL2StarProjection f‖ ≤ 2 * epsilon * ‖f‖ ^ 2 := by
    calc
      2 * ‖target.targetL2StarProjection f‖ * ‖f - target.targetL2StarProjection f‖ ≤
          2 * ‖target.targetL2StarProjection f‖ * (epsilon * ‖f‖) :=
        mul_le_mul_of_nonneg_left hresidual (mul_nonneg (by norm_num) (norm_nonneg _))
      _ ≤ 2 * ‖f‖ * (epsilon * ‖f‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprojection_upper (by norm_num))
          (mul_nonneg hepsilon_nonneg (norm_nonneg _))
      _ = 2 * epsilon * ‖f‖ ^ 2 := by ring
  calc
    (kappa - (2 * delta + delta ^ 2)) * (1 - epsilon) ^ 2 * ‖f‖ ^ 2 -
        2 * epsilon * ‖f‖ ^ 2 =
        (kappa - (2 * delta + delta ^ 2)) * ((1 - epsilon) ^ 2 * ‖f‖ ^ 2) -
          2 * epsilon * ‖f‖ ^ 2 := by ring
    _ ≤ (kappa - (2 * delta + delta ^ 2)) *
          ‖target.targetL2StarProjection f‖ ^ 2 - 2 * epsilon * ‖f‖ ^ 2 :=
      sub_le_sub_right hcoefficient_sq _
    _ ≤ (kappa - (2 * delta + delta ^ 2)) *
          ‖target.targetL2StarProjection f‖ ^ 2 -
            2 * ‖target.targetL2StarProjection f‖ *
              ‖f - target.targetL2StarProjection f‖ :=
      sub_le_sub_left hcross _
    _ ≤ _ := hbase

/-- A determinant and trace certificate for the raw direct-Taylor Gram gives
the relative target-projection covariance lower form at an arbitrary vector. -/
theorem normalizedOutputCovariance_lower_of_targetProjection_relativeResidual_ofRawTaylorDet
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta d T : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (htrace : target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M 0 0 +
      target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M 1 1 ≤ T)
    (hT : 0 < T) (f : Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / (T * max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2))
    (hresidual : ‖f - target.targetL2StarProjection f‖ ≤ epsilon * ‖f‖) :
    (d / (T * max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) *
        (1 - epsilon) ^ 2 * ‖f‖ ^ 2 - 2 * epsilon * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  exact target.normalizedOutputCovariance_lower_of_targetProjection_relativeResidual_viaRawTaylor
    hn z M hdelta
    (fun a => target.directTaylorCompressionTargetGram_quadratic_lower_of_det_lower_trace_upper
      (nonAmplitudeEnvironmentTuple n r z) M hd hdet htrace hT a)
    f epsilon hepsilon_nonneg hepsilon hcoefficient hresidual

/-- The raw determinant alone gives the relative target-projection covariance
lower form: its trace upper bound is now entirely deterministic. -/
theorem normalizedOutputCovariance_lower_relativeResidual_ofRawTaylorDet_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2))
    (hresidual : ‖f - target.targetL2StarProjection f‖ ≤ epsilon * ‖f‖) :
    (d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
      max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) *
        (1 - epsilon) ^ 2 * ‖f‖ ^ 2 - 2 * epsilon * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  exact target.normalizedOutputCovariance_lower_of_targetProjection_relativeResidual_viaRawTaylor
    hn z M hdelta
    (fun a => target.directTaylorCompressionTargetGram_quadratic_lower_of_det_lower_of_error
      hn (nonAmplitudeEnvironmentTuple n r z) M hdelta hd hdet a)
    f epsilon hepsilon_nonneg hepsilon hcoefficient hresidual

/-- The raw direct-Taylor determinant certificate supplies the initial
population-gradient PL inequality at a relatively target-aligned residual. -/
theorem populationGradient_pl_of_targetProjection_relativeResidual_ofRawTaylorDet
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta d T : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (htrace : target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M 0 0 +
      target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M 1 1 ≤ T)
    (hT : 0 < T) (epsilon : ℝ) (hepsilon_nonneg : 0 ≤ epsilon)
    (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / (T * max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        epsilon * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    (n : ℝ) *
        (2 * ((d / (T * max 1 target.centeredTargetL2Energy) -
          (2 * delta + delta ^ 2)) * (1 - epsilon) ^ 2 - 2 * epsilon)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) := by
  apply populationGradient_pl_of_normalizedOutputFeatureCovariance_energy_lower
    (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval
    (2 * ((d / (T * max 1 target.centeredTargetL2Energy) -
      (2 * delta + delta ^ 2)) * (1 - epsilon) ^ 2 - 2 * epsilon)) hn
  have hquadratic :=
    target.normalizedOutputCovariance_lower_of_targetProjection_relativeResidual_ofRawTaylorDet
      hn z M hdelta hd hdet htrace hT
      (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
      epsilon hepsilon_nonneg hepsilon hcoefficient hresidual
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss
      (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval] at hquadratic
  calc
    (2 * ((d / (T * max 1 target.centeredTargetL2Energy) -
      (2 * delta + delta ^ 2)) * (1 - epsilon) ^ 2 - 2 * epsilon)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval =
        ((d / (T * max 1 target.centeredTargetL2Energy) -
          (2 * delta + delta ^ 2)) * (1 - epsilon) ^ 2 - 2 * epsilon) *
          (2 * populationLoss (decodeInitialization z).1 (decodeInitialization z).2
            target.eval) := by ring
    _ ≤ _ := by
      convert hquadratic using 1
      ring

end RealTrigPolynomial

end

end MMNNTrain
