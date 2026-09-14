import MMNNTrain.InitializationFullEntryExplicitTailLogDegree
import MMNNTrain.InitializationPostEntryLowerResidualCaptureOrPL

/-!
The lower-residual post-entry route with its direct-Taylor source error
discharged at the established full-entry logarithmic degree.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- On the full-entry lower-residual shell, the explicit full-entry
logarithmic Taylor degree discharges the source-error premise of the
post-entry capture-or-PL alternative. -/
theorem initializationFullEntryResidualL2LowerShellEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_logDegree
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (hn : n ≠ 0) {delta tau d : ℝ} (hdelta : 0 < delta)
    (htau : 0 < tau) (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorHighTargetGram
      (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det)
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
  exact target.initializationFullEntryResidualL2LowerShellEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_det
    B A W H residualFloor hB hA hW etaKick etaInfinity z hz hn
    (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta)
    (fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_logDegree
      B A W H delta hn hH hW z hz.1 hdelta)
    htau hd hdet relativeError hrelativeError_nonneg hrelativeError hcoefficient hresidual
    q rho nmu epsilon hq hrho hmargin hscale hfloor

/-- The same lower-shell post-entry alternative with the auxiliary lower Gram
bound specialized to the literal high-target Gram determinant. -/
theorem initializationFullEntryResidualL2LowerShellEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_selfDet_logDegree
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (hn : n ≠ 0) {delta tau : ℝ} (hdelta : 0 < delta) (htau : 0 < tau)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det /
          ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
        (2 * (delta + tau) + (delta + tau) ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (q rho nmu epsilon : ℝ)
    (hq : q =
      ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det /
          ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
          (2 * (delta + tau) + (delta + tau) ^ 2)) * (1 - relativeError) ^ 2 -
        2 * relativeError - 2 * ((r : ℝ) * W *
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
  exact target.initializationFullEntryResidualL2LowerShellEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_logDegree
    B A W H residualFloor hB hA hW hH etaKick etaInfinity z hz hn
    (d := (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det)
    hdelta htau
    (target.directTaylorHighTargetGram_posSemidef (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det_nonneg le_rfl
    relativeError hrelativeError_nonneg hrelativeError hcoefficient hresidual
    q rho nmu epsilon hq hrho hmargin hscale hfloor

end RealTrigPolynomial

end

end MMNNTrain
