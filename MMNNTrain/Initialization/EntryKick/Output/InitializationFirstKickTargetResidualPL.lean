import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickRelativePL
import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickTargetResidualGradientEnergy

/-!
The determinant/high-Gram route to a loss-level PL inequality at the literal
first simultaneous update.  This is a deterministic composition of the raw
certificate, covariance transport, and relative residual transport.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A determinant-certified raw target-projection lower form gives a
post-kick population-loss PL inequality on full entry once its explicit
first-kick energy margin is nonnegative after the stated relative residual
movement loss. -/
theorem fullEntryEvent_populationGradientStep_pl_of_targetProjectionResidual_det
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
          target.continuous_eval‖)
    (q rho : ℝ)
    (hq : q =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) -
          (2 * (δ + τ) + (δ + τ) ^ 2)) * (1 - epsilon) ^ 2 - 2 * epsilon -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hrho : 0 ≤ rho) (hmargin : 0 ≤ q - 2 * rho)
    (hrelative :
      (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |eta| *
          (B + (n : ℝ) * A + target.coefficientSum) ≤
        rho * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    (n : ℝ) * (q - 2 * rho) *
        (2 * populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval) ≤
      (1 + rho) ^ 2 *
        trainableNormSq
          (populationGradient (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              eta)
            target.eval) := by
  apply fullEntryEvent_populationGradientStep_pl_of_relative_residual_energy
    B A W H hB hA hW z hz target eta hn q rho hrho hmargin
  · rw [hq]
    exact target.fullEntryEvent_trainableNormSq_populationGradientStep_lower_of_targetProjectionResidual_det
      B A W H hB hA hW z hz eta hn M hδ hτ hd hdet
      epsilon hepsilon_nonneg hepsilon hcoefficient hresidual
  · exact hrelative

end RealTrigPolynomial

end

end MMNNTrain
