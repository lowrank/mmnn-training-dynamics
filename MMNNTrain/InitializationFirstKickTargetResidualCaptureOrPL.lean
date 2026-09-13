import MMNNTrain.InitializationFirstKickCaptureOrPL
import MMNNTrain.InitializationFirstKickTargetResidualGradientEnergy

/-!
The determinant/high-Gram first-kick capture-or-PL alternative.  It is the
entry-level form compatible with the first-hitting dichotomy in the main
theorem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- On full entry, the determinant-certified target-projection certificate
either reaches the prescribed post-kick loss target immediately or supplies
the corresponding post-kick PL lower bound. -/
theorem fullEntryEvent_populationGradientStep_capture_or_pl_of_targetProjectionResidual_det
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
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (projectionError : ℝ) (hprojectionError_nonneg : 0 ≤ projectionError)
    (hprojectionError : projectionError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (q rho : ℝ)
    (hq : q =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) -
          (2 * (δ + τ) + (δ + τ) ^ 2)) * (1 - projectionError) ^ 2 -
        2 * projectionError -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hrho : 0 < rho) (hmargin : 0 ≤ q - 2 * rho)
    (hsmall :
      (1 + rho) *
          ((n : ℝ) * A * ((r : ℝ) * W *
            (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
              (B + (n : ℝ) * A + target.coefficientSum))) +
            ((n : ℝ) + 1) * |eta| *
              (B + (n : ℝ) * A + target.coefficientSum)) ≤
        rho * Real.sqrt (2 * epsilon)) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        target.eval ≤ epsilon ∨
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
  apply fullEntryEvent_populationGradientStep_capture_or_pl_of_energy
    B A W H hB hA hW z hz target eta hn q rho epsilon hepsilon hrho hmargin
  · rw [hq]
    exact target.fullEntryEvent_trainableNormSq_populationGradientStep_lower_of_targetProjectionResidual_det
      B A W H hB hA hW z hz eta hn M hδ hτ hd hdet
      projectionError hprojectionError_nonneg hprojectionError hcoefficient hresidual
  · exact hsmall

end RealTrigPolynomial

end

end MMNNTrain
