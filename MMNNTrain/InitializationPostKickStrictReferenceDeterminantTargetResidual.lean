import MMNNTrain.InitializationPostKickStrictReferenceDeterminantGoodEvent
import MMNNTrain.OuterCovariancePL

/-!
The deterministic PL handoff for the synchronized strict-reference and
initialized-determinant event.  The relative post-kick residual condition is
kept as an explicit analytic input.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- On the common strict-reference/determinant event, a relative
target-projection bound for the literal post-kick residual yields the
corresponding population-gradient PL inequality. -/
theorem initializationPostKick_populationGradientStep_pl_of_referenceDetGoodEvent_relativeResidual
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : 0 ≤ W)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
    (epsilon : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * (fullRadius + complementRadius) *
            (B + target.coefficientSum + (fullRadius + complementRadius))))) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * (fullRadius + complementRadius) +
              complementRadius)))))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))
          target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              (etaKick n r expansion))
            target.continuous_eval)‖ ≤
        epsilon * ‖residualL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))
          target.continuous_eval‖) :
    (n : ℝ) *
      (2 * ((d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * (fullRadius + complementRadius) *
            (B + target.coefficientSum + (fullRadius + complementRadius))))) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * (fullRadius + complementRadius) +
              complementRadius))))) * (1 - epsilon) ^ 2 - 2 * epsilon)) *
        populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))
          target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))
          target.eval) := by
  let parameters := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let kappa : ℝ :=
    d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
      2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * (fullRadius + complementRadius) *
          (B + target.coefficientSum + (fullRadius + complementRadius))))) -
      2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * (fullRadius + complementRadius) +
            complementRadius))))
  let residual := residualL2 (decodeInitialization z).1 parameters target.continuous_eval
  change (n : ℝ) * (2 * (kappa * (1 - epsilon) ^ 2 - 2 * epsilon)) *
      populationLoss (decodeInitialization z).1 parameters target.eval ≤
    trainableNormSq
      (populationGradient (decodeInitialization z).1 parameters target.eval)
  change ‖residual - target.targetL2StarProjection residual‖ ≤ epsilon * ‖residual‖ at hresidual
  have htarget : kappa * ‖target.targetL2StarProjection residual‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z (target.targetL2StarProjection residual))
        (target.targetL2StarProjection residual) := by
    dsimp only [kappa, residual]
    exact target.initializationPostKickCovariance_lower_on_target_of_referenceDetGoodEvent
      hn B A W H tau expansion fullRadius complementRadius hd hW hz hhighFull
      (target.targetL2StarProjection _)
      (by rw [← target.range_targetL2StarProjection]; exact ⟨residual, rfl⟩)
  have hprojection_lower : (1 - epsilon) * ‖residual‖ ≤
      ‖target.targetL2StarProjection residual‖ := by
    have htriangle : ‖residual‖ ≤ ‖residual - target.targetL2StarProjection residual‖ +
        ‖target.targetL2StarProjection residual‖ := by
      calc
        ‖residual‖ = ‖(residual - target.targetL2StarProjection residual) +
            target.targetL2StarProjection residual‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hprojection_upper : ‖target.targetL2StarProjection residual‖ ≤ ‖residual‖ :=
    target.norm_targetL2StarProjection_apply_le residual
  have hprojection_sq : (1 - epsilon) ^ 2 * ‖residual‖ ^ 2 ≤
      ‖target.targetL2StarProjection residual‖ ^ 2 := by
    calc
      (1 - epsilon) ^ 2 * ‖residual‖ ^ 2 = ((1 - epsilon) * ‖residual‖) ^ 2 := by ring
      _ ≤ ‖target.targetL2StarProjection residual‖ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mpr
          hprojection_lower
  have hcoefficient_sq : kappa * ((1 - epsilon) ^ 2 * ‖residual‖ ^ 2) ≤
      kappa * ‖target.targetL2StarProjection residual‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hprojection_sq (by simpa only [kappa] using hcoefficient)
  have hcross : 2 * ‖target.targetL2StarProjection residual‖ *
      ‖residual - target.targetL2StarProjection residual‖ ≤ 2 * epsilon * ‖residual‖ ^ 2 := by
    calc
      2 * ‖target.targetL2StarProjection residual‖ *
          ‖residual - target.targetL2StarProjection residual‖ ≤
          2 * ‖target.targetL2StarProjection residual‖ * (epsilon * ‖residual‖) := by
        exact mul_le_mul_of_nonneg_left hresidual (mul_nonneg (by norm_num) (norm_nonneg _))
      _ ≤ 2 * ‖residual‖ * (epsilon * ‖residual‖) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprojection_upper (by norm_num))
          (mul_nonneg hepsilon_nonneg (norm_nonneg _))
      _ = 2 * epsilon * ‖residual‖ ^ 2 := by ring
  have hnear := quadratic_lower_of_nearby_vector
    (initializationPostFirstKickOutputFeatureCovariance target (etaKick n r expansion) z)
    (initializationPostFirstKickOutputFeatureCovariance_isSelfAdjoint target
      (etaKick n r expansion) z)
    (initializationPostFirstKickOutputFeatureCovariance_quadratic_nonneg target
      (etaKick n r expansion) z)
    (by
      unfold initializationPostFirstKickOutputFeatureCovariance
      exact opNorm_normalizedOutputFeatureCovariance_le_one hn _ _)
    kappa residual (target.targetL2StarProjection residual) htarget
  have hcov : (kappa * (1 - epsilon) ^ 2 - 2 * epsilon) * ‖residual‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z residual) residual := by
    calc
      (kappa * (1 - epsilon) ^ 2 - 2 * epsilon) * ‖residual‖ ^ 2 =
          kappa * ((1 - epsilon) ^ 2 * ‖residual‖ ^ 2) - 2 * epsilon * ‖residual‖ ^ 2 := by
            ring
      _ ≤ kappa * ‖target.targetL2StarProjection residual‖ ^ 2 -
          2 * epsilon * ‖residual‖ ^ 2 := sub_le_sub_right hcoefficient_sq _
      _ ≤ kappa * ‖target.targetL2StarProjection residual‖ ^ 2 -
          2 * ‖target.targetL2StarProjection residual‖ *
            ‖residual - target.targetL2StarProjection residual‖ := sub_le_sub_left hcross _
      _ ≤ _ := hnear
  apply populationGradient_pl_of_normalizedOutputFeatureCovariance_energy_lower
    (decodeInitialization z).1 parameters target.continuous_eval
    (2 * (kappa * (1 - epsilon) ^ 2 - 2 * epsilon)) hn
  unfold initializationPostFirstKickOutputFeatureCovariance at hcov
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss
      (decodeInitialization z).1 parameters target.continuous_eval] at hcov
  calc
    2 * (kappa * (1 - epsilon) ^ 2 - 2 * epsilon) *
        populationLoss (decodeInitialization z).1 parameters target.eval =
        (kappa * (1 - epsilon) ^ 2 - 2 * epsilon) *
          (2 * populationLoss (decodeInitialization z).1 parameters target.eval) := by ring
    _ ≤ inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1 parameters
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval))
        (residualL2 (decodeInitialization z).1 parameters target.continuous_eval) := by
          simpa only [parameters, residual] using hcov

end RealTrigPolynomial

end

end MMNNTrain
