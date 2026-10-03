import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetCoreGoodEvent
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetStoppedRegionCertificate

/-!
# Core analytic-net stopped-region certificate

The core good event already contains the analytic net, lower residual shell,
source alignment, and both post-kick chord events.  This module uses those
membership projections directly and derives the time-zero entry alternative
from the stopped-ball product-energy field.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The chord lower constant exposed by core-good-event membership. -/
def initializationPostKickAnalyticCurveNetCoreChordLower
    (n r : ℕ) (H expansion scoreRadius : ℝ) : ℝ :=
  (Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
    Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2

/-- The chord upper constant exposed by core-good-event membership. -/
def initializationPostKickAnalyticCurveNetCoreChordUpper
    (target : RealTrigPolynomial) (n r : ℕ)
    (B A W H expansion : ℝ) : ℝ :=
  Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) +
    Real.sqrt (r : ℝ) * |expansion| *
      Real.sqrt (fullEntryCompactifiedExactScoreEnergyUpper n r B A W target)

/-- Direct stopped-region certificate on the analytic-net core good event.
Shell, alignment, and chord membership are extracted internally, and the
entry alternative follows from the stopped-ball energy bound at its center. -/
noncomputable def initializedMMNNStoppedRegionCertificate_of_analyticCurveNetCore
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
    (hparametrixPositive : ∀ z
      (hz : z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius),
      let hm := target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz
      0 < initializationPostFirstKickTargetHardCutoffParametrixNormConstant
        hr target expansion hlower
          (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion by
              dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
              positivity)
          hscale hcutoff hm.2.2.2.1 hm.2.2.2.2)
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
          initializationPostFirstKickTargetHardCutoffParametrixNormConstant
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
      nmu ≤ initializationPostKickAnalyticCurveNetStoppedBallConstant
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
      target.initializationPostKickAnalyticCurveNet_productTangentKernelEnergyLowerOnTrainableBall
        hn hr hN expansion hB hA hW hH hstep hepsilonNet hlower hupper hscale hcutoff
          hexpansion hreach etaInfinity residualFloor (3 * rho / 4) alpha beta
          (by positivity) halpha hbeta hbeta_lt_one hm.2.1 hm.2.2.1 hm.1
          hm.2.2.2.1 hm.2.2.2.2 hcenteredEnergy
          (hparametrixPositive z hz) (hparametrixBudget z hz) htransport
    intro parameters hparameters
    have hloss : 0 ≤ populationLoss (decodeInitialization z).1 parameters target.eval :=
      populationLoss_nonneg _ _ _
    calc
      nmu * populationLoss (decodeInitialization z).1 parameters target.eval ≤
          initializationPostKickAnalyticCurveNetStoppedBallConstant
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
        dsimp only [initializationPostKickAnalyticCurveNetStoppedBallConstant]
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

end RealTrigPolynomial

end

end MMNNTrain
