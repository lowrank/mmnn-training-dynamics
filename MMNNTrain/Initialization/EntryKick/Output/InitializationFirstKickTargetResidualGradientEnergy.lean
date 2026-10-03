import MMNNTrain.Initialization.EntryKick.Covariance.InitializationFirstKickLocalCovarianceEnergy
import MMNNTrain.Model.Target.TargetResidualCovarianceLower

/-!
The first-kick gradient-energy lower bound obtained from the determinant
high-Gram certificate at the raw residual.  The Taylor, determinant, and
relative target-projection conditions are deliberately retained as analytic
inputs; this file only performs their exact deterministic handoff through the
literal simultaneous update.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- On full entry, a determinant-certified high-target-Gram lower form and a
relative target-projection estimate for the raw residual give an explicit lower
bound for the full population-gradient squared norm at the literal first
simultaneous update. -/
theorem fullEntryEvent_trainableNormSq_populationGradientStep_lower_of_targetProjectionResidual_det
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (eta : ℝ) (hn : n ≠ 0) (M : ℕ) {δ τ d : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ)
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ).det)
    (epsilon : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        epsilon * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    (n : ℝ) *
      (((d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) -
          (2 * (δ + τ) + (δ + τ) ^ 2)) * (1 - epsilon) ^ 2 - 2 * epsilon -
          2 * ((r : ℝ) * W *
            (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
              (B + (n : ℝ) * A + target.coefficientSum)))) *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ ^ 2 -
        2 * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ *
          ((n : ℝ) * A * ((r : ℝ) * W *
            (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
              (B + (n : ℝ) * A + target.coefficientSum))) +
            ((n : ℝ) + 1) * |eta| *
              (B + (n : ℝ) * A + target.coefficientSum))) ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval) := by
  let c : ℝ := d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
    max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2)
  let κ : ℝ := c * (1 - epsilon) ^ 2 - 2 * epsilon
  have hcov := target.normalizedOutputCovariance_lower_of_targetProjection_relativeResidual_det
    hn z M hδ hτ hd hdet
    (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
    epsilon hepsilon_nonneg hepsilon hcoefficient hresidual
  have hraw : κ * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval))
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval) := by
    calc
      κ * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ^ 2 =
          c * (1 - epsilon) ^ 2 * ‖residualL2 (decodeInitialization z).1
            (decodeInitialization z).2 target.continuous_eval‖ ^ 2 -
            2 * epsilon * ‖residualL2 (decodeInitialization z).1
              (decodeInitialization z).2 target.continuous_eval‖ ^ 2 := by
        dsimp only [κ]
        ring
      _ ≤ _ := by simpa only [c] using hcov
  simpa only [κ] using
    fullEntryEvent_trainableNormSq_populationGradientStep_lower_of_rawResidualCovariance
      B A W H hB hA hW z hz target eta hn κ hraw

end RealTrigPolynomial

end

end MMNNTrain
