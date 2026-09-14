import MMNNTrain.InitializationPostEntryLowerResidualSelfDetEntryCondition
import MMNNTrain.InitializationTrigonometricFiveCovarianceEntryTailCertificate

/-!
The terminal covariance-shell theorem with the explicit self-determinant
entry interface.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- The direct covariance/full-entry shell reaches the paper horizon from
uniform self-determinant target-projection data and the explicit later tail. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_trigonometricFiveRowGramDetEvent_selfDet
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H delta sigma residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : n ≠ 0) (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ delta / 1875)
    (etaKick etaInfinity : ℝ) (hdelta : 0 < delta) (tau : ℝ) (htau : 0 < tau)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1) (q rho nmu epsilon hessianBound : ℝ)
    (hepsilon : 0 < epsilon) (hnmu : 0 < nmu) (hrho : 0 < rho)
    (hmargin : 0 ≤ q - 2 * rho)
    (hscale : nmu * (1 + rho) ^ 2 = 2 * (n : ℝ) * (q - 2 * rho))
    (hfloor : (n : ℝ) * A * ((r : ℝ) * W *
      (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |etaKick| * (B + (n : ℝ) * A + target.coefficientSum) ≤
      rho * residualFloor)
    (hentryData : ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      0 ≤ (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det /
          ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
        (2 * (delta + tau) + (delta + tau) ^ 2) ∧
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ∧
      q = ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau).det /
          ((1 + (delta + tau)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
          (2 * (delta + tau) + (delta + tau) ^ 2)) * (1 - relativeError) ^ 2 -
        2 * relativeError - 2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (htail : ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z)
        (initializedMMNNPostEntryGradientSq (n := n) (r := r) target etaKick etaInfinity z)
        etaKick etaInfinity hessianBound nmu) :
    1 - ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) delta)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializedMMNNPaperFirstHittingEvent (n := n) (r := r) target etaKick etaInfinity nmu
          epsilon) := by
  apply target.highProbability_initializedMMNN_paperFirstHitting_of_trigonometricFiveRowGramDetEvent
    B A W H delta sigma residualFloor hB hA hW hH hn hsigma hsigma_lower etaKick etaInfinity
    hessianBound nmu epsilon hepsilon hnmu
  · exact target.initializationFullEntryResidualL2LowerShellEvent_entryCondition_of_targetProjectionResidual_selfDet_logDegree
      B A W H residualFloor hB hA hW hH etaKick etaInfinity hn delta tau hdelta htau relativeError
      hrelativeError_nonneg hrelativeError (fun z hz ↦ (hentryData z hz).1)
      (fun z hz ↦ (hentryData z hz).2.1) q rho nmu epsilon
      (fun z hz ↦ (hentryData z hz).2.2) hrho hmargin hscale hfloor
  · exact htail

end RealTrigPolynomial

end

end MMNNTrain
