import MMNNTrain.InitializationFirstKickTargetResidualCaptureOrPL
import MMNNTrain.InitializationPostEntryCaptureOrPL

/-!
The determinant/high-Gram entry alternative at time zero of the actual
initialized post-entry run.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The determinant-certified target-projection first-kick argument yields
the exact capture-or-standard-PL alternative at time zero of the initialized
post-entry run. -/
theorem fullEntryEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_det
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (hn : n ≠ 0) (M : ℕ) {δ τ d : ℝ}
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
    (q rho nmu : ℝ)
    (hq : q =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) -
          (2 * (δ + τ) + (δ + τ) ^ 2)) * (1 - projectionError) ^ 2 -
        2 * projectionError -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hrho : 0 < rho) (hmargin : 0 ≤ q - 2 * rho)
    (hscale : nmu * (1 + rho) ^ 2 = 2 * (n : ℝ) * (q - 2 * rho))
    (hsmall :
      (1 + rho) *
          ((n : ℝ) * A * ((r : ℝ) * W *
            (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
              (B + (n : ℝ) * A + target.coefficientSum))) +
            ((n : ℝ) + 1) * |etaKick| *
              (B + (n : ℝ) * A + target.coefficientSum)) ≤
        rho * Real.sqrt (2 * epsilon)) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 := by
  apply initializedMMNNPostEntry_capture_or_pl_of_firstKick target etaKick etaInfinity z epsilon nmu
  apply capture_or_pl_of_scaled_energy_lower
    _ _ (n : ℝ) q rho nmu epsilon hrho hscale
  exact target.fullEntryEvent_populationGradientStep_capture_or_pl_of_targetProjectionResidual_det
    B A W H hB hA hW z hz etaKick hn M hδ hτ hd hdet epsilon hepsilon
    projectionError hprojectionError_nonneg hprojectionError hcoefficient hresidual
    q rho hq hrho hmargin hsmall

end RealTrigPolynomial

end

end MMNNTrain
