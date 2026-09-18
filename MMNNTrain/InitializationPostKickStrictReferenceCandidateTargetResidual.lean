import MMNNTrain.InitializationPostKickStrictReferenceCandidateTargetGram
import MMNNTrain.OuterCovariancePL

/-!
Target-projection transport for the literal frozen-high determinant margin.

The candidate determinant certificate controls the post-kick covariance only
on `span {1, target}`.  This module performs the exact deterministic extension
to a residual with a relative target-projection defect, then converts that
energy inequality to the literal first-kick population-gradient PL form.
The relative residual condition remains an explicit input for the later
stopped-trajectory argument.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The literal frozen-high determinant margin extends from the target space
to any post-kick vector whose component off that space is relatively small. -/
theorem initializationPostFirstKickCovariance_lower_of_candidate_det_relativeResidual
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    {d covarianceError : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta
      (nonAmplitudeEnvironmentTuple n r z) high).det)
    (hcomparison :
      ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
          initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta
            (nonAmplitudeEnvironmentTuple n r z) high‖ ≤ covarianceError)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        covarianceError)
    (hresidual : ‖f - target.targetL2StarProjection f‖ ≤ epsilon * ‖f‖) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        covarianceError) * (1 - epsilon) ^ 2 * ‖f‖ ^ 2 - 2 * epsilon * ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target eta z f) f := by
  let kappa : ℝ :=
    d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
      covarianceError
  have hbase := target.initializationPostFirstKickOutputCovariance_lower_on_target_of_candidate_det
    hn eta z high hd hdet hcomparison (target.targetL2StarProjection f) (by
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
  have hcoefficient_sq : kappa * ((1 - epsilon) ^ 2 * ‖f‖ ^ 2) ≤
      kappa * ‖target.targetL2StarProjection f‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hprojection_sq (by simpa only [kappa] using hcoefficient)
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
  have hnear := quadratic_lower_of_nearby_vector
    (initializationPostFirstKickOutputFeatureCovariance target eta z)
    (initializationPostFirstKickOutputFeatureCovariance_isSelfAdjoint target eta z)
    (initializationPostFirstKickOutputFeatureCovariance_quadratic_nonneg target eta z)
    (by
      unfold initializationPostFirstKickOutputFeatureCovariance
      exact opNorm_normalizedOutputFeatureCovariance_le_one hn _ _)
    kappa f (target.targetL2StarProjection f) (by simpa only [kappa] using hbase)
  calc
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        covarianceError) * (1 - epsilon) ^ 2 * ‖f‖ ^ 2 - 2 * epsilon * ‖f‖ ^ 2 =
        kappa * ((1 - epsilon) ^ 2 * ‖f‖ ^ 2) - 2 * epsilon * ‖f‖ ^ 2 := by
          dsimp only [kappa]
          ring
    _ ≤ kappa * ‖target.targetL2StarProjection f‖ ^ 2 - 2 * epsilon * ‖f‖ ^ 2 :=
      sub_le_sub_right hcoefficient_sq _
    _ ≤ kappa * ‖target.targetL2StarProjection f‖ ^ 2 -
        2 * ‖target.targetL2StarProjection f‖ * ‖f - target.targetL2StarProjection f‖ :=
      sub_le_sub_left hcross _
    _ ≤ _ := hnear

/-- At the exact first-kick residual, the frozen-high determinant and a
relative target-projection estimate yield a population-gradient PL inequality. -/
theorem initializationPostFirstKick_populationGradientStep_pl_of_candidate_det_relativeResidual
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    {d covarianceError : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta
      (nonAmplitudeEnvironmentTuple n r z) high).det)
    (hcomparison :
      ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
          initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta
            (nonAmplitudeEnvironmentTuple n r z) high‖ ≤ covarianceError)
    (epsilon : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        covarianceError)
    (hresidual :
      ‖residualL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              eta)
            target.continuous_eval)‖ ≤
        epsilon * ‖residualL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.continuous_eval‖) :
    (n : ℝ) *
      (2 * ((d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        covarianceError) * (1 - epsilon) ^ 2 - 2 * epsilon)) *
        populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval) := by
  let parameters := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta
  apply populationGradient_pl_of_normalizedOutputFeatureCovariance_energy_lower
    (decodeInitialization z).1 parameters target.continuous_eval
    (2 * ((d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
      covarianceError) * (1 - epsilon) ^ 2 - 2 * epsilon)) hn
  have hcov :=
    target.initializationPostFirstKickCovariance_lower_of_candidate_det_relativeResidual
    hn eta z high hd hdet hcomparison
    (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)
    epsilon hepsilon_nonneg hepsilon hcoefficient (by simpa only [parameters] using hresidual)
  unfold initializationPostFirstKickOutputFeatureCovariance at hcov
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss
      (decodeInitialization z).1 parameters target.continuous_eval] at hcov
  calc
    2 * ((d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        covarianceError) * (1 - epsilon) ^ 2 - 2 * epsilon) *
        populationLoss (decodeInitialization z).1 parameters target.eval =
        ((d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
          covarianceError) * (1 - epsilon) ^ 2 - 2 * epsilon) *
          (2 * populationLoss (decodeInitialization z).1 parameters target.eval) := by ring
    _ ≤ inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1 parameters
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval))
        (residualL2 (decodeInitialization z).1 parameters target.continuous_eval) := hcov

end RealTrigPolynomial

end

end MMNNTrain
