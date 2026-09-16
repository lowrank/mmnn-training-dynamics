import MMNNTrain.InitializationConstantModeEntryTailCertificate

/-!
The conditional paper-horizon conclusion from the constant-mode entry ledger.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- A calibrated constant-mode entry ledger reaches the actual paper-horizon
hitting event once its later scheduled trajectory tail is verified. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_constantModeEntryEvent
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H a threshold tau scalarEpsilon lambda : ℝ)
    (N : ℕ) (etaKick etaInfinity hessianBound nmu targetEpsilon rho : ℝ)
    (hprob : 1 - constantModeEntryFailureCharge (n := n) (r := r)
      target B A W H threshold tau scalarEpsilon lambda N ≤
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationConstantModeEntryEvent (n := n) (r := r) target B A W H a lambda)))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hn : n ≠ 0)
    (htargetEpsilon : 0 < targetEpsilon) (hnmu : 0 < nmu) (hrho : 0 < rho)
    (hmargin : 0 ≤
      constantModeFirstKickCoefficient target n r B A W etaKick lambda - 2 * rho)
    (hscale : nmu * (1 + rho) ^ 2 =
      2 * (n : ℝ) *
        (constantModeFirstKickCoefficient target n r B A W etaKick lambda - 2 * rho))
    (hsmall : (1 + rho) *
      constantModeFirstKickResidualError target n r B A W etaKick ≤
        rho * Real.sqrt (2 * targetEpsilon))
    (htail : ∀ z ∈ initializationConstantModeEntryEvent (n := n) (r := r)
      target B A W H a lambda,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z)
        (initializedMMNNPostEntryGradientSq (n := n) (r := r) target etaKick etaInfinity z)
        etaKick etaInfinity hessianBound nmu) :
    1 - ENNReal.ofReal
      (constantModeEntryFailureCharge (n := n) (r := r)
        target B A W H threshold tau scalarEpsilon lambda N) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializedMMNNPaperFirstHittingEvent (n := n) (r := r)
            target etaKick etaInfinity nmu targetEpsilon) := by
  exact highProbability_initializedMMNN_paperFirstHitting_of_entryTail
    target etaKick etaInfinity hessianBound nmu targetEpsilon
      (target.initializedMMNNEntryTailCertificate_of_constantModeEntryEvent
        B A W H a threshold tau scalarEpsilon lambda N etaKick etaInfinity hessianBound nmu
        targetEpsilon rho hprob hB hA hW hn htargetEpsilon hnmu hrho hmargin hscale hsmall htail)

end RealTrigPolynomial

end

end MMNNTrain
