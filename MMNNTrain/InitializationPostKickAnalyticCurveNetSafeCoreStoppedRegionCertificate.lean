import MMNNTrain.InitializationPostKickAnalyticCurveNetCoreStoppedRegionCertificate
import MMNNTrain.InitializationPostKickAnalyticCurveNetSafeParametrixRidge
import MMNNTrain.InitializationFullEntryPaperStoppedRadiusBudget
import MMNNTrain.InitializationStoppedRegionCanonicalBudget

/-!
# Safe-parametrix certificate on the analytic-net core event

This is the core stopped-region route with the safe norm majorant `1 + B`.
It preserves the concrete core event and the canonical full-entry scalar
reductions while removing the separate positivity premise for the original
parametrix norm constant.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Product-energy constant for the safe analytic-net ridge. -/
def initializationPostKickAnalyticCurveNetSafeStoppedBallConstant
    {n r d L N : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilon lower upper scale cutoff postRadius beta : ℝ)
    (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) : ℝ :=
  (n : ℝ) * (2 *
    ((initializationPostKickAnalyticCurveNetSafeTargetRidgeConstant
        (d := d) (L := L) (N := N) target expansion B A W H step epsilon
          lower upper scale cutoff hr hlower hupper hscale hcutoff hzLower hzUpper *
        (1 - beta) ^ 2 - 2 * beta) -
      2 * ((r : ℝ) * W * ((n : ℝ) + 1) * postRadius)))

/-- Direct stopped-region certificate on the concrete core event, using the
safe parametrix norm majorant. -/
noncomputable def initializedMMNNStoppedRegionCertificate_of_analyticCurveNetSafeCore
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure scale cutoff etaInfinity E rho nmu epsilon alpha beta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilonNet : 0 ≤ epsilonNet)
    (hscoreRadius : 0 ≤ scoreRadius) (hsourceRadiusPos : 0 < sourceRadius)
    (hscoreFailure : 0 ≤ scoreFailure) (hshellFailure : 0 ≤ shellFailure)
    (hsourceRadius : sourceRadius ≤ alpha * residualFloor)
    (hscoreMargin : 0 ≤
      Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hlower : 0 < initializationPostKickAnalyticCurveNetCoreChordLower
      n r H expansion scoreRadius)
    (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff) (hexpansion : 0 < expansion)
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
    (hparametrixBudget : ∀ z
      (hz : z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius),
      let hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz
      initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower
            (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
              target n r B A W H expansion by
                dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
                positivity)
            hscale hcutoff hm.2.2.2.1 hm.2.2.2.2 +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilonNet target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower
              (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
                target n r B A W H expansion by
                  dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
                  positivity)
              hscale hcutoff hm.2.2.2.1 hm.2.2.2.2 < 1)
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
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius),
      let hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz
      nmu ≤ initializationPostKickAnalyticCurveNetSafeStoppedBallConstant
        (d := d) (L := L) (N := N) target expansion B A W H step epsilonNet
          (initializationPostKickAnalyticCurveNetCoreChordLower n r H expansion scoreRadius)
          (initializationPostKickAnalyticCurveNetCoreChordUpper target n r B A W H expansion)
          scale cutoff (3 * rho / 4) beta hr hlower
          (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion by
              dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
              positivity)
          hscale hcutoff hm.2.2.2.1 hm.2.2.2.2)
    (hentryUpper : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E)
    (hbudget : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      4 * E * etaInfinity *
          initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity
            nmu epsilon z ≤ (3 * rho / 4) ^ 2)
    (hmargin : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target
            (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0) rho * E) ≤
          (rho / 10) ^ 2)
    (hstable : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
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
  let R := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let good := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n r d L N B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
  let failure := fullEntryGaussianFailureBudget n r B A W H +
    postKickAnalyticCurveNetFailureBudget n r d L N epsilonNet +
      scoreFailure + shellFailure + (1 / 3 : ℝ) / sourceRadius ^ 2
  have hupper : 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
      target n r B A W H expansion := by
    dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
    positivity
  have hpl : ∀ z ∈ good,
      ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
        ((initializedPopulationGradientRun target
          (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
        target.eval (3 * rho / 4) nmu := by
    intro z hz
    have hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
      hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz
    have henergy :=
      target.initializationPostKickAnalyticCurveNet_safeProductTangentKernelEnergyLowerOnTrainableBall
        hn hr hN expansion hB hA hW hH hstep hepsilonNet hlower hupper hscale hcutoff
          hexpansion hreach etaInfinity residualFloor (3 * rho / 4) alpha beta
          (by positivity) halpha hbeta hbeta_lt_one hm.2.1 hm.2.2.1 hm.1
          hm.2.2.2.1 hm.2.2.2.2 hcenteredEnergy (hparametrixBudget z hz) htransport
    intro parameters hparameters
    have hloss : 0 ≤ populationLoss (decodeInitialization z).1 parameters target.eval :=
      populationLoss_nonneg _ _ _
    calc
      nmu * populationLoss (decodeInitialization z).1 parameters target.eval ≤
          initializationPostKickAnalyticCurveNetSafeStoppedBallConstant
            (d := d) (L := L) (N := N) target expansion B A W H step epsilonNet
              (initializationPostKickAnalyticCurveNetCoreChordLower
                n r H expansion scoreRadius)
              (initializationPostKickAnalyticCurveNetCoreChordUpper
                target n r B A W H expansion)
              scale cutoff (3 * rho / 4) beta hr hlower hupper hscale hcutoff
                hm.2.2.2.1 hm.2.2.2.2 *
            populationLoss (decodeInitialization z).1 parameters target.eval :=
        mul_le_mul_of_nonneg_right (hplStrength z hz) hloss
      _ ≤ _ := by
        dsimp only [initializationPostKickAnalyticCurveNetSafeStoppedBallConstant]
        apply henergy
        simpa only [initializedPopulationGradientRun, exactPopulationGradientRun,
          concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
          populationGradientTrajectory, learningRate_zero, Nat.zero_add] using hparameters
  apply initializedMMNNStoppedRegionCertificate_of_goodEventManuscriptBudget
    target good failure B A W H (etaKick n r expansion) etaInfinity E rho nmu epsilon
  · dsimp only [failure, fullEntryGaussianFailureBudget,
      postKickAnalyticCurveNetFailureBudget]
    positivity
  · simpa only [good, failure, R] using
      target.measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower
        hn hr hN hB hA hW hH hepsilonNet hsourceRadiusPos hscore hshell
  · intro z hz
    exact (target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
      hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz).1 |>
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
  · simpa only [good, R] using hentryUpper
  · simpa only [good, R] using hbudget
  · intro z hz
    exact initializedMMNNPostEntry_entryAlternative_of_productTangentKernelEnergyLowerOnBall
      target (etaKick n r expansion) etaInfinity epsilon (3 * rho / 4) nmu z
        (by positivity) (hpl z hz)
  · simpa only [good, R] using hmargin
  · simpa only [good, R] using hstable
  · exact hpl

/-- Canonical full-entry scalar specialization of the safe core certificate.
The stopped radius is the manuscript `paperStoppedRadius`, and its eventwise
path budget is discharged internally from `hfirstKick`, `hstepBudget`, and
`hlogBudget`. -/
noncomputable def initializedMMNNStoppedRegionCertificate_of_analyticCurveNetSafeCoreCanonicalBudget
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure scale cutoff etaInfinity nmu epsilon alpha beta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilonNet : 0 ≤ epsilonNet)
    (hscoreRadius : 0 ≤ scoreRadius) (hsourceRadiusPos : 0 < sourceRadius)
    (hscoreFailure : 0 ≤ scoreFailure) (hshellFailure : 0 ≤ shellFailure)
    (hsourceRadius : sourceRadius ≤ alpha * residualFloor)
    (hscoreMargin : 0 ≤
      Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hlower : 0 < initializationPostKickAnalyticCurveNetCoreChordLower
      n r H expansion scoreRadius)
    (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff) (hexpansion : 0 < expansion)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon)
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
    (hparametrixBudget : ∀ z
      (hz : z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius),
      let hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz
      initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower
            (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
              target n r B A W H expansion by
                dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
                positivity)
            hscale hcutoff hm.2.2.2.1 hm.2.2.2.2 +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilonNet target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower
              (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
                target n r B A W H expansion by
                  dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
                  positivity)
              hscale hcutoff hm.2.2.2.1 hm.2.2.2.2 < 1)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius
                (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius
                (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4)))
    (hplStrength : ∀ z
      (hz : z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius),
      let hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz
      nmu ≤ initializationPostKickAnalyticCurveNetSafeStoppedBallConstant
        (d := d) (L := L) (N := N) target expansion B A W H step epsilonNet
          (initializationPostKickAnalyticCurveNetCoreChordLower n r H expansion scoreRadius)
          (initializationPostKickAnalyticCurveNetCoreChordUpper target n r B A W H expansion)
          scale cutoff
          (3 * paperStoppedRadius
            (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4)
          beta hr hlower
          (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion by
              dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
              positivity)
          hscale hcutoff hm.2.2.2.1 hm.2.2.2.2)
    (hfirstKick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (hstepBudget : etaInfinity * nmu ≤ 1 / 4)
    (hlogBudget : 1 / 2 ≤ Real.log
      (2 * fullEntryPostEntryEnergyCap target n B A / epsilon))
    (hwidth : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      225 * etaInfinity *
          fullEntryPostEntryTangentDiagonalCap target n r B A W
            (etaKick n r expansion)
            (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) ≤
        2 * initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity
          nmu epsilon z)
    (hcurvature : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) +
          (n : ℝ) * (A +
            (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
                paperStoppedRadius
                  (fullEntryPostEntryEnergyCap target n B A) epsilon nmu)) +
          target.coefficientSum)
        (A + (etaKick n r expansion *
          Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
            paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu))
        ((r : ℝ) * W ^ 2) ≤ 1) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target (etaKick n r expansion) etaInfinity nmu epsilon := by
  let E := fullEntryPostEntryEnergyCap target n B A
  let rho := paperStoppedRadius E epsilon nmu
  let good := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n r d L N B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion) step epsilonNet scoreRadius residualFloor sourceRadius
  apply target.initializedMMNNStoppedRegionCertificate_of_analyticCurveNetSafeCore
    hn hr hN expansion B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure scale cutoff etaInfinity E rho nmu epsilon alpha beta
      hB hA hW hH hstep hepsilonNet hscoreRadius hsourceRadiusPos
      hscoreFailure hshellFailure hsourceRadius hscoreMargin hcenteredEnergy hlower
      hscale hcutoff hexpansion hInfinity hKick hnmu hrate hepsilon
      (paperStoppedRadius_nonneg E epsilon nmu) halpha hbeta hbeta_lt_one hreach
      hscore hshell hparametrixBudget (by simpa only [rho, E] using htransport)
      (by simpa only [rho, E] using hplStrength) _ _ _ _
  · intro z hz
    have hzFull : z ∈ fullEntryEvent n r B A W H :=
      (target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz).1 |>
          mem_initializationPostKickAnalyticCurveNetGoodEvent |>.1
    exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
      target B A W H (etaKick n r expansion) etaInfinity hB hA hW hInfinity hKick
        z hzFull hfirstKick
  · intro z hz
    have hzFull : z ∈ fullEntryEvent n r B A W H :=
      (target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz).1 |>
          mem_initializationPostKickAnalyticCurveNetGoodEvent |>.1
    simpa only [rho, E] using
      fullEntryEvent_initializedMMNNPaperHorizon_budget_of_paperStoppedRadius
        target B A W H (etaKick n r expansion) etaInfinity nmu epsilon hB hA hW
          hcenteredEnergy hInfinity hKick hnmu hepsilon hfirstKick hstepBudget hlogBudget z hzFull
  · intro z hz
    have hzFull : z ∈ fullEntryEvent n r B A W H :=
      (target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz).1 |>
          mem_initializationPostKickAnalyticCurveNetGoodEvent |>.1
    apply fullEntryEvent_candidateMargin_of_postEntryTangentCap
      target B A W H (etaKick n r expansion) etaInfinity E rho hB hA hW
        hInfinity hKick z hzFull
    · dsimp only [E]
      exact fullEntryPostEntryEnergyCap_pos_of_centeredTargetL2Energy_pos
        target n B A hB hA hcenteredEnergy |>.le
    · exact paperStoppedRadius_nonneg E epsilon nmu
    · exact fullEntryPostEntryTangentMargin_of_manuscriptBudget_and_widthCalibration
        target B A W (etaKick n r expansion) etaInfinity E rho nmu epsilon
          (by
            dsimp only [E]
            exact fullEntryPostEntryEnergyCap_pos_of_centeredTargetL2Energy_pos
              target n B A hB hA hcenteredEnergy |>.le)
          hInfinity z
          (by
            simpa only [rho, E] using
              fullEntryEvent_initializedMMNNPaperHorizon_budget_of_paperStoppedRadius
                target B A W H (etaKick n r expansion) etaInfinity nmu epsilon
                  hB hA hW hcenteredEnergy hInfinity hKick hnmu hepsilon hfirstKick
                  hstepBudget hlogBudget z hzFull)
          (by simpa only [good, rho, E] using hwidth z hz)
  · intro _ _ t _
    exact fullEntryManuscriptBudgetCurvatureSchedule
      target B A W (etaKick n r expansion) etaInfinity rho hB hA hInfinity hKick
        (paperStoppedRadius_nonneg E epsilon nmu)
        (by simpa only [rho, E] using hcurvature) t

end RealTrigPolynomial

end

end MMNNTrain
