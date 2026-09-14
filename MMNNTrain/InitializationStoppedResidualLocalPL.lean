import MMNNTrain.OuterCovarianceResidualLocalPerturbation
import MMNNTrain.OuterFeatureL2StoppedBall
import MMNNTrain.TargetResidualCovarianceLower

/-!
The local covariance-to-PL handoff along an initialized stopped ball.

The determinant certificate is used only at the current residual, so this
module does not assert an impossible global finite-rank covariance ridge.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A determinant-certified target-projection estimate at a current residual,
together with a stopped-ball outer-feature perturbation, gives local PL.
The relative target-projection estimate remains an analytic trajectory input. -/
theorem populationGradient_pl_of_targetProjection_relativeResidual_det_on_trainableBall
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (parameters : TrainableParameters n r)
    (M : ℕ) {δ τ d : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ)
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorHighTargetGram
      (nonAmplitudeEnvironmentTuple n r z) M τ).det)
    (epsilon : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        epsilon * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖)
    (q radius W : ℝ)
    (hq : q =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2)) *
          (1 - epsilon) ^ 2 - 2 * epsilon)
    (hradius : 0 ≤ radius) (hW : 0 ≤ W)
    (hrow : ∀ k, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ W)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius) :
    (n : ℝ) * (2 * (q - 2 * (W * ((n : ℝ) + 1) * radius))) *
        populationLoss (decodeInitialization z).1 parameters target.eval ≤
      trainableNormSq (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  have hlocal : q * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval))
        (residualL2 (decodeInitialization z).1 parameters target.continuous_eval) := by
    calc
      q * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ ^ 2 =
          (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2)) *
              (1 - epsilon) ^ 2 *
                ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ ^ 2 -
              2 * epsilon *
                ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ ^ 2 := by
            rw [hq]
            ring
      _ ≤ _ := target.normalizedOutputCovariance_lower_of_targetProjection_relativeResidual_det
        hn z M hδ hτ hd hdet
        (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)
        epsilon hepsilon_nonneg hepsilon hcoefficient hresidual
  have hfeatureError : 0 ≤ W * ((n : ℝ) + 1) * radius :=
    mul_nonneg (mul_nonneg hW (by positivity)) hradius
  apply populationGradient_pl_of_localOutputCovariance_lower_and_outerFeatureL2_close
    (decodeInitialization z).1 (decodeInitialization z).2 parameters target.continuous_eval q
    (W * ((n : ℝ) + 1) * radius) hfeatureError hn hlocal
  intro k
  calc
    ‖outerFeatureL2 (decodeInitialization z).1 (decodeInitialization z).2 k -
        outerFeatureL2 (decodeInitialization z).1 parameters k‖ ≤
        (∑ i, |(decodeInitialization z).1.outerWeight k i|) * ((n : ℝ) + 1) * radius :=
      norm_sub_outerFeatureL2_le_of_trainableEuclideanDistance_le
        (decodeInitialization z).1 (decodeInitialization z).2 parameters k radius hball
    _ = (∑ i, |(decodeInitialization z).1.outerWeight k i|) *
          (((n : ℝ) + 1) * radius) := by ring
    _ ≤ W * (((n : ℝ) + 1) * radius) :=
      mul_le_mul_of_nonneg_right (hrow k) (mul_nonneg (by positivity) hradius)
    _ = W * ((n : ℝ) + 1) * radius := by ring

end RealTrigPolynomial

end

end MMNNTrain
