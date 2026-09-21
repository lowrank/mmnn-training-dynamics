import MMNNTrain.InitializationPostKickStrictReferenceDeterminantTargetResidual
import MMNNTrain.InitializedMainTheorem

/-!
The synchronized strict-reference first-kick certificate, translated to the
literal time-zero entry condition of the initialized post-entry run.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The covariance margin supplied by the synchronized strict-reference and
initialized-determinant event after the two first-kick transport losses. -/
def initializationPostKickReferenceDeterminantMargin
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W fullRadius complementRadius expansion d : ℝ) : ℝ :=
  d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * (fullRadius + complementRadius) *
        (B + target.coefficientSum + (fullRadius + complementRadius))))) -
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum + 2 * (fullRadius + complementRadius) +
          complementRadius))))

/-- The literal residual at the iterate reached by the first kick. -/
def initializationPostKickResidual
    (target : RealTrigPolynomial) (n r : ℕ) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  residualL2 (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r expansion))
    target.continuous_eval

/-- The target projection defect required to turn a target-subspace covariance
margin into a population-gradient PL inequality at first-kick entry. -/
def HasInitializationPostKickRelativeTargetResidual
    (target : RealTrigPolynomial) (n r : ℕ) (expansion epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ) : Prop :=
  ‖initializationPostKickResidual target n r expansion z -
      target.targetL2StarProjection
        (initializationPostKickResidual target n r expansion z)‖ ≤
    epsilon * ‖initializationPostKickResidual target n r expansion z‖

/-- The deterministic strict-reference first-kick PL inequality is exactly the
time-zero entry alternative of the initialized post-entry experiment. -/
theorem initializedMMNNPostEntry_pl_zero_of_referenceDetGoodEvent_relativeResidual
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : 0 ≤ W)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
    (epsilon nmu etaInfinity : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hmargin_nonneg : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hnmu : nmu ≤ (n : ℝ) *
      (2 * ((initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d) * (1 - epsilon) ^ 2 -
        2 * epsilon)))
    (hresidual : HasInitializationPostKickRelativeTargetResidual
      target n r expansion epsilon z) :
    nmu * initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
  let coefficient := (n : ℝ) *
    (2 * ((initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d) * (1 - epsilon) ^ 2 -
      2 * epsilon))
  let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
  have hfirst :=
    initializationPostKick_populationGradientStep_pl_of_referenceDetGoodEvent_relativeResidual
      target hn B A W H tau expansion fullRadius complementRadius hd hW hz hhighFull epsilon
      hepsilon_nonneg hepsilon
      (by
        simpa only [initializationPostKickReferenceDeterminantMargin] using hmargin_nonneg)
      (by
        simpa only [HasInitializationPostKickRelativeTargetResidual,
          initializationPostKickResidual] using hresidual)
  have hloss0 : run.postEntryLossTrace 0 =
      populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) target.eval := by
    simp [run, initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
      ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
      populationLossTrace, populationGradientTrajectory, learningRate_zero, Nat.zero_add]
  have hgradient0 : trainableNormSq (run.parameterGradient (run.postEntryTrajectory 0)) =
      trainableNormSq
        (populationGradient (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) target.eval) := by
    simp [run, initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
      populationGradientTrajectory, learningRate_zero, Nat.zero_add]
  have hfirstRun : coefficient * run.postEntryLossTrace 0 ≤
      trainableNormSq (run.parameterGradient (run.postEntryTrajectory 0)) := by
    rw [hloss0, hgradient0]
    simpa [coefficient, initializationPostKickReferenceDeterminantMargin] using hfirst
  have hloss_nonneg : 0 ≤ run.postEntryLossTrace 0 := run.postEntryLossTrace_nonneg 0
  have hscale : nmu * run.postEntryLossTrace 0 ≤ coefficient * run.postEntryLossTrace 0 := by
    apply mul_le_mul_of_nonneg_right
    · simpa only [coefficient] using hnmu
    · exact hloss_nonneg
  simpa only [run, initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq] using
    hscale.trans hfirstRun

/-- A strictly positive common-event margin supplies its natural width-scaled
entry PL constant without a separate scalar choice. -/
theorem initializedMMNNPostEntry_pl_zero_of_referenceDetGoodEvent_relativeResidual_of_margin_pos
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : 0 ≤ W)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
    (epsilon etaInfinity : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hresidual : HasInitializationPostKickRelativeTargetResidual
      target n r expansion epsilon z) :
    ((n : ℝ) *
      (2 * ((initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d) * (1 - epsilon) ^ 2 -
        2 * epsilon))) *
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
  apply initializedMMNNPostEntry_pl_zero_of_referenceDetGoodEvent_relativeResidual
    target hn B A W H tau expansion fullRadius complementRadius hd hW hz hhighFull epsilon
    ((n : ℝ) *
      (2 * ((initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d) * (1 - epsilon) ^ 2 -
        2 * epsilon))) etaInfinity
    hepsilon_nonneg hepsilon hmargin.le (by rfl) hresidual

end RealTrigPolynomial

end

end MMNNTrain
