import MMNNTrain.InitializationPostEntryLowerResidualLogDegree

/-!
Uniform entry-condition packaging for the lower residual shell.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Pointwise self-determinant target-projection data supplies the initialized
entry alternative uniformly on the full-entry lower-residual shell. -/
theorem initializationFullEntryResidualL2LowerShellEvent_entryCondition_of_targetProjectionResidual_selfDet_logDegree
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (etaKick etaInfinity : ℝ) (hn : n ≠ 0) (delta tau : ℝ)
    (hdelta : 0 < delta) (htau : 0 < tau) (relativeError : ℝ)
    (hrelativeError_nonneg : 0 ≤ relativeError) (hrelativeError : relativeError < 1)
    (hcoefficient : ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      0 ≤ (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det /
          ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
        (2 * (delta + tau) + (delta + tau) ^ 2))
    (hresidual : ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (q rho nmu epsilon : ℝ)
    (hq : ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      q = ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det /
          ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
          (2 * (delta + tau) + (delta + tau) ^ 2)) * (1 - relativeError) ^ 2 -
        2 * relativeError - 2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hrho : 0 < rho) (hmargin : 0 ≤ q - 2 * rho)
    (hscale : nmu * (1 + rho) ^ 2 = 2 * (n : ℝ) * (q - 2 * rho))
    (hfloor : (n : ℝ) * A * ((r : ℝ) * W *
      (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |etaKick| * (B + (n : ℝ) * A + target.coefficientSum) ≤
      rho * residualFloor) :
    ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq (n := n) (r := r) target etaKick etaInfinity z 0 := by
  intro z hz
  exact target.initializationFullEntryResidualL2LowerShellEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_selfDet_logDegree
    B A W H residualFloor hB hA hW hH etaKick etaInfinity z hz hn hdelta htau relativeError
    hrelativeError_nonneg hrelativeError (hcoefficient z hz) (hresidual z hz) q rho nmu epsilon
    (hq z hz) hrho hmargin hscale hfloor

end RealTrigPolynomial

end

end MMNNTrain
