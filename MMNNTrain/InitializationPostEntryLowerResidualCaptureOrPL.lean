import MMNNTrain.InitializationFirstKickLowerResidualPL
import MMNNTrain.InitializationPostEntryCaptureOrPL

/-!
The lower-residual first-kick PL route at time zero of the post-entry run.

The lower residual shell controls the relative first-kick movement directly,
so this bridge does not require the alternative absolute movement comparison
against the target loss scale.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The determinant-certified target-projection argument on the full-entry
lower-residual shell gives the literal initialized post-entry capture-or-PL
alternative. -/
theorem initializationFullEntryResidualL2LowerShellEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_det
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (hn : n ≠ 0) (M : ℕ) {delta tau d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (htau : 0 < tau) (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M tau).det)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (delta + tau) + (delta + tau) ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (q rho nmu epsilon : ℝ)
    (hq : q =
      (d / ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (delta + tau) + (delta + tau) ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hrho : 0 < rho) (hmargin : 0 ≤ q - 2 * rho)
    (hscale : nmu * (1 + rho) ^ 2 = 2 * (n : ℝ) * (q - 2 * rho))
    (hfloor :
      (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |etaKick| * (B + (n : ℝ) * A + target.coefficientSum) ≤
        rho * residualFloor) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 := by
  apply initializedMMNNPostEntry_capture_or_pl_of_firstKick target etaKick etaInfinity z epsilon nmu
  apply capture_or_pl_of_scaled_energy_lower _ _ (n : ℝ) q rho nmu epsilon hrho hscale
  right
  exact target.initializationFullEntryResidualL2LowerShellEvent_populationGradientStep_pl_of_targetProjectionResidual_det
    B A W H residualFloor hB hA hW z hz etaKick hn M hdelta htau hd hdet
    relativeError hrelativeError_nonneg hrelativeError hcoefficient hresidual q rho hq
    hrho.le hmargin hfloor

end RealTrigPolynomial

end

end MMNNTrain
