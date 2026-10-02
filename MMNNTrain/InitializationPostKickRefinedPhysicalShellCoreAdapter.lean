import MMNNTrain.InitializationPostKickRefinedPhysicalShellTailReduction
import MMNNTrain.InitializationPostKickAnalyticCurveNetCoreStoppedRegionCertificate
import MMNNTrain.InitializationPostKickAnalyticCurveNetSafeCoreStoppedRegionCertificate

/-!
# Refined physical shell adapter for the analytic core

The analytic core already contains the lower and upper compactified chord
events.  Intersecting it with the refined order-two derivative event therefore
supplies all geometric fields required by the safe population parametrix.
This file packages that projection, leaving only the scalar local calibration,
the two defect-radius shares, and the analytic-net operator share explicit.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Direct safe-parametrix adapter on the intersection of the existing
analytic core and the refined second-derivative event.  In particular, no
eventwise tangent-Lipschitz, Taylor-remainder, or chord-membership premise
remains. -/
theorem initializationPostFirstKick_safeParametrixBudget_of_analyticCore_and_refinedSecondDerivativeGoodEvent
    {n r d L netN derivativeN : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hderivativeN : 0 < derivativeN)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H R step epsilonNet scoreRadius residualFloor sourceRadius alpha : ℝ)
    {scale U cutoff nodeBound energyBound kickBound : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (hepsilonNet : 0 ≤ epsilonNet)
    (hscoreRadius : 0 ≤ scoreRadius) (halpha : 0 ≤ alpha)
    (hsourceRadius : sourceRadius ≤ alpha * residualFloor)
    (hscoreMargin : 0 ≤
      Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hlower : 0 < initializationPostKickAnalyticCurveNetCoreChordLower
      n r H expansion scoreRadius)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2)
    (hwindow : U / scale ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ}
    (hzCore : z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n r d L netN B A W H R step epsilonNet scoreRadius residualFloor sourceRadius)
    (hzDerivative : z ∈ initializationPostFirstKickRefinedSecondDerivativeGoodEvent
      n r derivativeN target expansion nodeBound energyBound kickBound)
    (hcap : 0 ≤ initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
      n r derivativeN nodeBound energyBound kickBound)
    (hcalibration :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      let upper := initializationPostKickAnalyticCurveNetCoreChordUpper
        target n r B A W H expansion
      (2 * Real.sqrt (r : ℝ) * C) *
        (2 * (U / scale) * upper +
          (2 * Real.sqrt (r : ℝ) * C) * (U / scale) ^ 2) ≤
        (Real.sqrt (initializationPostKickAnalyticCurveNetCoreChordLower
          n r H expansion scoreRadius)) ^ 2 / 2)
    (hconstantRadius :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          (initializationPostKickAnalyticCurveNetCoreChordLower
            n r H expansion scoreRadius)
          (initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion)
          (Real.sqrt (r : ℝ) * C) (2 * Real.sqrt (r : ℝ) * C)
          scale U cutoff 1 0 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          (initializationPostKickAnalyticCurveNetCoreChordLower
            n r H expansion scoreRadius)
          (initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion)
          (Real.sqrt (r : ℝ) * C) (2 * Real.sqrt (r : ℝ) * C)
          scale U cutoff (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hoperator :
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L netN B A W H step epsilonNet target expansion ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r
          (initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion)) :
    let hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
      hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hzCore
    initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower
            (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
              target n r B A W H expansion by
                dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
                positivity)
            hscale hcutoff hm.2.2.2.1 hm.2.2.2.2 +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L netN B A W H step epsilonNet target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower
              (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
                target n r B A W H expansion by
                  dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
                  positivity)
              hscale hcutoff hm.2.2.2.1 hm.2.2.2.2 < 1 := by
  let lower := initializationPostKickAnalyticCurveNetCoreChordLower
    n r H expansion scoreRadius
  let upper := initializationPostKickAnalyticCurveNetCoreChordUpper
    target n r B A W H expansion
  have hupper : 0 ≤ upper := by
    dsimp only [upper, initializationPostKickAnalyticCurveNetCoreChordUpper]
    positivity
  have hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
    hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hzCore
  have hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower := by
    simpa only [lower, initializationPostKickAnalyticCurveNetCoreChordLower] using hm.2.2.2.1
  have hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper := by
    simpa only [upper, initializationPostKickAnalyticCurveNetCoreChordUpper] using hm.2.2.2.2
  have hsafe :=
    target.initializationPostFirstKick_safeParametrixBudget_of_secondDerivativeGoodEvent
      hr hderivativeN expansion B A W H hB hA hW hH hstep hepsilonNet
      hlower hupper hscale hU hcutoff h2cutoff hwindow hzLower hzUpper
      hzDerivative hcap hcalibration hconstantRadius hcenteredRadius hoperator
  simpa only [lower, upper] using hsafe

/-- Safe-core stopped-region certificate whose literal good event is the
intersection of the analytic core and the refined derivative event.  This is
the structurally sound form of the refined-shell route: its additional tail
is charged in the certificate probability, and refined membership is never
inferred from analytic-core membership alone. -/
noncomputable def initializedMMNNStoppedRegionCertificate_of_analyticCurveNetRefinedSafeCore
    {n r d L netN derivativeN : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hnetN : 0 < netN) (hderivativeN : 0 < derivativeN)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure derivativeFailure nodeBound energyBound kickBound
      scale U cutoff etaInfinity E rho nmu epsilon alpha beta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilonNet : 0 ≤ epsilonNet)
    (hscoreRadius : 0 ≤ scoreRadius) (hsourceRadiusPos : 0 < sourceRadius)
    (hscoreFailure : 0 ≤ scoreFailure) (hshellFailure : 0 ≤ shellFailure)
    (hderivativeFailure : 0 ≤ derivativeFailure)
    (hsourceRadius : sourceRadius ≤ alpha * residualFloor)
    (hscoreMargin : 0 ≤
      Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hlower : 0 < initializationPostKickAnalyticCurveNetCoreChordLower
      n r H expansion scoreRadius)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2)
    (hwindow : U / scale ≤ cutoff) (hexpansion : 0 < expansion)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (hrho : 0 ≤ rho)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (hscore :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤ scoreFailure)
    (hshell :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent
          target B A W H residualFloor)ᶜ ≤ shellFailure)
    (hderivativeTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
          n r derivativeN target expansion nodeBound energyBound kickBound)ᶜ ≤
        derivativeFailure)
    (hcap : 0 ≤ initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
      n r derivativeN nodeBound energyBound kickBound)
    (hlocalCalibration :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      let upper := initializationPostKickAnalyticCurveNetCoreChordUpper
        target n r B A W H expansion
      (2 * Real.sqrt (r : ℝ) * C) *
        (2 * (U / scale) * upper +
          (2 * Real.sqrt (r : ℝ) * C) * (U / scale) ^ 2) ≤
        (Real.sqrt (initializationPostKickAnalyticCurveNetCoreChordLower
          n r H expansion scoreRadius)) ^ 2 / 2)
    (hconstantRadius :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          (initializationPostKickAnalyticCurveNetCoreChordLower n r H expansion scoreRadius)
          (initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion)
          (Real.sqrt (r : ℝ) * C) (2 * Real.sqrt (r : ℝ) * C)
          scale U cutoff 1 0 ≤ target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          (initializationPostKickAnalyticCurveNetCoreChordLower n r H expansion scoreRadius)
          (initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion)
          (Real.sqrt (r : ℝ) * C) (2 * Real.sqrt (r : ℝ) * C)
          scale U cutoff (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hoperator :
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L netN B A W H step epsilonNet target expansion ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r
          (initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion))
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)))
    (hplStrength : ∀ z
      (hz : z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L netN B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius),
      let hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz
      nmu ≤ initializationPostKickAnalyticCurveNetSafeStoppedBallConstant
        (d := d) (L := L) (N := netN) target expansion B A W H step epsilonNet
          (initializationPostKickAnalyticCurveNetCoreChordLower n r H expansion scoreRadius)
          (initializationPostKickAnalyticCurveNetCoreChordUpper target n r B A W H expansion)
          scale cutoff (3 * rho / 4) beta hr hlower
          (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion by
              dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]; positivity)
          hscale hcutoff hm.2.2.2.1 hm.2.2.2.2)
    (hentryUpper : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L netN B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E)
    (hbudget : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L netN B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      4 * E * etaInfinity * initializedMMNNPaperHorizon target
        (etaKick n r expansion) etaInfinity nmu epsilon z ≤ (3 * rho / 4) ^ 2)
    (hmargin : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L netN B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target
            (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0) rho * E) ≤
          (rho / 10) ^ 2)
    (hstable : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L netN B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      ∀ t < initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity
        nmu epsilon z,
        learningRate (etaKick n r expansion) etaInfinity (t + 1) *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
              (n : ℝ) * (A + (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
              target.coefficientSum)
            (A + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
            ((r : ℝ) * W ^ 2) ≤ 1) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target (etaKick n r expansion) etaInfinity nmu epsilon := by
  let R := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let core := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n r d L netN B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
  let derivative := initializationPostFirstKickRefinedSecondDerivativeGoodEvent
    n r derivativeN target expansion nodeBound energyBound kickBound
  let good := core ∩ derivative
  let coreFailure := fullEntryGaussianFailureBudget n r B A W H +
    postKickAnalyticCurveNetFailureBudget n r d L netN epsilonNet +
      scoreFailure + shellFailure + (1 / 3 : ℝ) / sourceRadius ^ 2
  let failure := coreFailure + derivativeFailure
  have hupper : 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
      target n r B A W H expansion := by
    dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
    positivity
  have hcore : 1 - coreFailure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real core := by
    simpa only [core, coreFailure, R] using
      target.measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower
        hn hr hnetN hB hA hW hH hepsilonNet hsourceRadiusPos hscore hshell
  have hgood : 1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real good := by
    have hinter := measureReal_inter_compl_lower_of_measure_le
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) core derivativeᶜ hcore
      (by simpa only [derivative] using hderivativeTail)
    simpa only [good, failure, compl_compl, sub_sub] using hinter
  have hpl : ∀ z ∈ good,
      ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
        ((initializedPopulationGradientRun target
          (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
        target.eval (3 * rho / 4) nmu := by
    intro z hz
    have hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
      hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz.1
    have hparametrix :=
      target.initializationPostFirstKick_safeParametrixBudget_of_analyticCore_and_refinedSecondDerivativeGoodEvent
        hn hr hderivativeN expansion B A W H R step epsilonNet scoreRadius residualFloor
        sourceRadius alpha hB hA hW hH hstep.le hepsilonNet hscoreRadius halpha
        hsourceRadius hscoreMargin hlower hscale hU hcutoff h2cutoff hwindow
        hz.1 hz.2 hcap hlocalCalibration hconstantRadius hcenteredRadius hoperator
    have henergy :=
      target.initializationPostKickAnalyticCurveNet_safeProductTangentKernelEnergyLowerOnTrainableBall
        hn hr hnetN expansion hB hA hW hH hstep hepsilonNet hlower hupper hscale hcutoff
          hexpansion hreach etaInfinity residualFloor (3 * rho / 4) alpha beta
          (by positivity) halpha hbeta hbeta_lt_one hm.2.1 hm.2.2.1 hm.1
          hm.2.2.2.1 hm.2.2.2.2 hcenteredEnergy hparametrix htransport
    intro parameters hparameters
    have hloss : 0 ≤ populationLoss (decodeInitialization z).1 parameters target.eval :=
      populationLoss_nonneg _ _ _
    calc
      nmu * populationLoss (decodeInitialization z).1 parameters target.eval ≤
          initializationPostKickAnalyticCurveNetSafeStoppedBallConstant
            (d := d) (L := L) (N := netN) target expansion B A W H step epsilonNet
              (initializationPostKickAnalyticCurveNetCoreChordLower
                n r H expansion scoreRadius)
              (initializationPostKickAnalyticCurveNetCoreChordUpper
                target n r B A W H expansion)
              scale cutoff (3 * rho / 4) beta hr hlower hupper hscale hcutoff
                hm.2.2.2.1 hm.2.2.2.2 *
            populationLoss (decodeInitialization z).1 parameters target.eval :=
        mul_le_mul_of_nonneg_right (hplStrength z hz.1) hloss
      _ ≤ _ := by
        dsimp only [initializationPostKickAnalyticCurveNetSafeStoppedBallConstant]
        apply henergy
        simpa only [initializedPopulationGradientRun, exactPopulationGradientRun,
          concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
          populationGradientTrajectory, learningRate_zero, Nat.zero_add] using hparameters
  apply initializedMMNNStoppedRegionCertificate_of_goodEventManuscriptBudget
    target good failure B A W H (etaKick n r expansion) etaInfinity E rho nmu epsilon
  · dsimp only [failure, coreFailure, fullEntryGaussianFailureBudget,
      postKickAnalyticCurveNetFailureBudget]
    positivity
  · exact hgood
  · intro z hz
    exact (target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
      hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz.1).1 |>
        mem_initializationPostKickAnalyticCurveNetGoodEvent |>.1
  · exact hB
  · exact hA
  · exact hW
  · exact hInfinity
  · exact hKick
  · exact hnmu
  · exact hrate
  · exact hepsilon
  · exact hrho
  · intro z hz; exact hentryUpper z hz.1
  · intro z hz; exact hbudget z hz.1
  · intro z hz
    exact initializedMMNNPostEntry_entryAlternative_of_productTangentKernelEnergyLowerOnBall
      target (etaKick n r expansion) etaInfinity epsilon (3 * rho / 4) nmu z
        (by positivity) (hpl z hz)
  · intro z hz; exact hmargin z hz.1
  · intro z hz; exact hstable z hz.1
  · exact hpl

end RealTrigPolynomial

end

end MMNNTrain
