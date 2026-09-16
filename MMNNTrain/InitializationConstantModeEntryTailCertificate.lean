import MMNNTrain.InitializedEntryTailMainTheorem
import MMNNTrain.InitializationConstantModeEntryProbability
import MMNNTrain.InitializationFullEntryGaussianBudgetNonneg
import MMNNTrain.MeasureRealProbabilityLowerBound

/-!
The constant-mode entry event as an initialized first-hitting certificate.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- The exact failure charge of the common constant-mode entry event. -/
def constantModeEntryFailureCharge (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H threshold tau scalarEpsilon lambda : ℝ) (N : ℕ) : ℝ :=
  fullEntryGaussianFailureBudget n r B A W H +
    (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
      Real.exp (-threshold / 4) * ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
    Real.exp (-scalarEpsilon ^ 2 /
      (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initialSourceOutputTargetProjectionRelativeEvent target (n := n) (r := r)
        (constantModeTargetProjectionError lambda))ᶜ

/-- Every exact constant-mode entry failure charge is nonnegative. -/
theorem constantModeEntryFailureCharge_nonneg (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H threshold tau scalarEpsilon lambda : ℝ) (N : ℕ) :
    0 ≤ constantModeEntryFailureCharge (n := n) (r := r)
      target B A W H threshold tau scalarEpsilon lambda N := by
  unfold constantModeEntryFailureCharge
  have hgrid : 0 ≤
      ∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
        Real.exp (-threshold / 4) * ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
    positivity
  have hsource : 0 ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initialSourceOutputTargetProjectionRelativeEvent target (n := n) (r := r)
          (constantModeTargetProjectionError lambda))ᶜ := ENNReal.toReal_nonneg
  nlinarith [fullEntryGaussianFailureBudget_nonneg n r B A W H,
    (Real.exp_pos (-scalarEpsilon ^ 2 /
      (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))).le]

/-- A calibrated common constant-mode event supplies an initialized
first-hitting certificate once its later stopped trajectory is supplied. -/
noncomputable def initializedMMNNEntryTailCertificate_of_constantModeEntryEvent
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
    InitializedMMNNEntryTailCertificate (n := n) (r := r)
      target etaKick etaInfinity hessianBound nmu targetEpsilon where
  good := initializationConstantModeEntryEvent (n := n) (r := r) target B A W H a lambda
  failure := ENNReal.ofReal
    (constantModeEntryFailureCharge target B A W H threshold tau scalarEpsilon lambda N)
  good_probability := one_sub_ofReal_le_measure_of_one_sub_le_measureReal
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) _
    (constantModeEntryFailureCharge_nonneg target B A W H threshold tau scalarEpsilon lambda N)
    hprob
  epsilon_pos := htargetEpsilon
  nmu_pos := hnmu
  entry := fun z hz =>
    mem_initializationConstantModeEntryEvent_initializedMMNNPostEntry_capture_or_pl
      target B A W H hB hA hW etaKick etaInfinity z a lambda targetEpsilon rho nmu hz hn
      htargetEpsilon.le hrho hmargin hscale hsmall
  tail := htail

end RealTrigPolynomial
end

end MMNNTrain
