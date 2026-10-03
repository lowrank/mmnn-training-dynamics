import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetStoppedBallEnergy
import MMNNTrain.Initialization.Trajectory.InitializationStoppedRegionAnalyticCurveNetCertificate

/-!
# Direct analytic-net stopped-region certificate

This module inserts the calibrated analytic-net stopped-ball energy theorem
into the stopped-region certificate assembly.  The empirical covariance ridge,
population comparison, and residual-alignment transport no longer appear as
abstract premises.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The explicit stopped-ball product-energy constant obtained from the
analytic-net target ridge after residual and parameter transport. -/
def initializationPostKickAnalyticCurveNetStoppedBallConstant
    {n r d L N : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilon lower upper scale cutoff postRadius beta : ℝ)
    (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) : ℝ :=
  (n : ℝ) *
    (2 * ((initializationPostKickAnalyticCurveNetTargetRidgeConstant
        (d := d) (L := L) (N := N) target expansion
          B A W H step epsilon lower upper scale cutoff
          hr hlower hupper hscale hcutoff hzLower hzUpper *
          (1 - beta) ^ 2 - 2 * beta) -
      2 * ((r : ℝ) * W * ((n : ℝ) + 1) * postRadius)))

/-- The strongest direct stopped-region certificate currently supplied by the
analytic curve net and calibrated hard-cutoff parametrix.  Its remaining
premises are explicit event inclusions and scalar dynamics/calibration
inequalities. -/
noncomputable def initializedMMNNStoppedRegionCertificate_of_analyticCurveNetCalibratedParametrix
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilonNet lower upper scale cutoff etaInfinity E rho nmu epsilon
      residualFloor alpha beta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilonNet : 0 ≤ epsilonNet)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (hexpansion : 0 < expansion)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (hrho : 0 ≤ rho)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (hzShell : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet,
      z ∈ initializationFullEntryResidualL2LowerShellEvent
        target B A W H residualFloor)
    (hzSource : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet,
      z ∈ initialSourceOutputTargetProjectionRelativeEvent
        target (n := n) (r := r) alpha)
    (hzLower : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet,
      z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
        n r target expansion lower)
    (hzUpper : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet,
      z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
        n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hparametrixPositive : ∀ z
      (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet),
      0 < initializationPostFirstKickTargetHardCutoffParametrixNormConstant
        hr target expansion hlower hupper hscale hcutoff (hzLower z hz) (hzUpper z hz))
    (hparametrixBudget : ∀ z
      (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet),
      initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff (hzLower z hz) (hzUpper z hz) +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilonNet target expansion *
          initializationPostFirstKickTargetHardCutoffParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff
              (hzLower z hz) (hzUpper z hz) < 1)
    (htransport : ∀ z
      (_hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet),
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)))
    (hplStrength : ∀ z
      (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet),
      nmu ≤ initializationPostKickAnalyticCurveNetStoppedBallConstant
        (d := d) (L := L) (N := N) target expansion
          B A W H step epsilonNet lower upper scale cutoff (3 * rho / 4) beta
          hr hlower hupper hscale hcutoff (hzLower z hz) (hzUpper z hz))
    (hentryUpper : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet,
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E)
    (hbudget : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet,
      4 * E * etaInfinity *
          initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity
            nmu epsilon z ≤ (3 * rho / 4) ^ 2)
    (hentry : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet,
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target
            (etaKick n r expansion) etaInfinity z 0)
    (hmargin : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet,
      4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target
            (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0) rho * E) ≤
          (rho / 10) ^ 2)
    (hstable : ∀ z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet,
      ∀ t < initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity
        nmu epsilon z,
        learningRate (etaKick n r expansion) etaInfinity (t + 1) *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
              (n : ℝ) *
                (A + (etaKick n r expansion *
                  Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
              target.coefficientSum)
            (A + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
            ((r : ℝ) * W ^ 2) ≤ 1) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target (etaKick n r expansion) etaInfinity nmu epsilon := by
  apply initializedMMNNStoppedRegionCertificate_of_analyticCurveNetManuscriptBudget
    target hn hr hN B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion) step epsilonNet
      (etaKick n r expansion) etaInfinity E rho nmu epsilon hB hA hW hH
      hepsilonNet hInfinity hKick hnmu hrate hepsilon hrho
      hentryUpper hbudget hentry hmargin hstable
  intro z hz
  have henergy :=
    target.initializationPostKickAnalyticCurveNet_productTangentKernelEnergyLowerOnTrainableBall
      hn hr hN expansion hB hA hW hH hstep hepsilonNet hlower hupper hscale hcutoff
        hexpansion hreach etaInfinity residualFloor (3 * rho / 4) alpha beta
        (by positivity) halpha hbeta hbeta_lt_one (hzShell z hz) (hzSource z hz) hz
        (hzLower z hz) (hzUpper z hz) hcenteredEnergy (hparametrixPositive z hz)
        (hparametrixBudget z hz) (htransport z hz)
  intro parameters hparameters
  have hloss : 0 ≤ populationLoss (decodeInitialization z).1 parameters target.eval :=
    populationLoss_nonneg _ _ _
  calc
    nmu * populationLoss (decodeInitialization z).1 parameters target.eval ≤
        initializationPostKickAnalyticCurveNetStoppedBallConstant
          (d := d) (L := L) (N := N) target expansion
            B A W H step epsilonNet lower upper scale cutoff (3 * rho / 4) beta
            hr hlower hupper hscale hcutoff (hzLower z hz) (hzUpper z hz) *
          populationLoss (decodeInitialization z).1 parameters target.eval :=
      mul_le_mul_of_nonneg_right (hplStrength z hz) hloss
    _ ≤ _ := by
      dsimp only [initializationPostKickAnalyticCurveNetStoppedBallConstant]
      apply henergy
      simpa only [initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
        populationGradientTrajectory, learningRate_zero, Nat.zero_add] using hparameters

end RealTrigPolynomial

end

end MMNNTrain
