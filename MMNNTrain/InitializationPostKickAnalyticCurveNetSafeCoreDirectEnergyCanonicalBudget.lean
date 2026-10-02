import MMNNTrain.InitializationFullEntryDirectPostEntryEnergy
import MMNNTrain.InitializationPostKickAnalyticCurveNetSafeCoreStoppedRegionCertificate

/-!
# Safe analytic-net core certificate with direct first-update energy

The direct coordinate estimate for the literal first update replaces the
incompatible first-kick curvature condition.  Adding one to that estimate
gives an automatically positive deterministic energy cap for the canonical
paper stopped radius.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A strictly positive version of the direct post-entry energy cap. -/
def fullEntryPositiveDirectPostEntryEnergyCap
    (target : RealTrigPolynomial) (n : ℕ) (B A etaKick : ℝ) : ℝ :=
  1 + fullEntryDirectPostEntryEnergyCap target n B A etaKick

theorem fullEntryPositiveDirectPostEntryEnergyCap_pos
    (target : RealTrigPolynomial) (n : ℕ) (B A etaKick : ℝ) :
    0 < fullEntryPositiveDirectPostEntryEnergyCap target n B A etaKick := by
  unfold fullEntryPositiveDirectPostEntryEnergyCap fullEntryDirectPostEntryEnergyCap
  positivity

namespace RealTrigPolynomial

/-- Canonical safe-core certificate based on the literal first-update energy
bound.  In particular, this statement has no first-kick curvature premise. -/
noncomputable def
    initializedMMNNStoppedRegionCertificate_of_analyticCurveNetSafeCoreDirectEnergyCanonicalBudget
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
                (fullEntryPositiveDirectPostEntryEnergyCap
                  target n B A (etaKick n r expansion)) epsilon nmu / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius
                (fullEntryPositiveDirectPostEntryEnergyCap
                  target n B A (etaKick n r expansion)) epsilon nmu / 4)))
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
            (fullEntryPositiveDirectPostEntryEnergyCap
              target n B A (etaKick n r expansion)) epsilon nmu / 4)
          beta hr hlower
          (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion by
              dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]
              positivity)
          hscale hcutoff hm.2.2.2.1 hm.2.2.2.2)
    (hstepBudget : etaInfinity * nmu ≤ 1 / 4)
    (hlogBudget : 1 / 2 ≤ Real.log
      (2 * fullEntryPositiveDirectPostEntryEnergyCap
        target n B A (etaKick n r expansion) / epsilon))
    (hwidth : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      225 * etaInfinity *
          fullEntryPostEntryTangentDiagonalCap target n r B A W
            (etaKick n r expansion)
            (paperStoppedRadius
              (fullEntryPositiveDirectPostEntryEnergyCap
                target n B A (etaKick n r expansion)) epsilon nmu) ≤
        2 * initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity
          nmu epsilon z)
    (hcurvature : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              paperStoppedRadius
                (fullEntryPositiveDirectPostEntryEnergyCap
                  target n B A (etaKick n r expansion)) epsilon nmu) +
          (n : ℝ) * (A +
            (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
                paperStoppedRadius
                  (fullEntryPositiveDirectPostEntryEnergyCap
                    target n B A (etaKick n r expansion)) epsilon nmu)) +
          target.coefficientSum)
        (A + (etaKick n r expansion *
          Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
            paperStoppedRadius
              (fullEntryPositiveDirectPostEntryEnergyCap
                target n B A (etaKick n r expansion)) epsilon nmu))
        ((r : ℝ) * W ^ 2) ≤ 1) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target (etaKick n r expansion) etaInfinity nmu epsilon := by
  let E := fullEntryPositiveDirectPostEntryEnergyCap
    target n B A (etaKick n r expansion)
  let rho := paperStoppedRadius E epsilon nmu
  let good := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n r d L N B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion) step epsilonNet scoreRadius residualFloor sourceRadius
  have hE : 0 < E := by
    dsimp only [E]
    exact fullEntryPositiveDirectPostEntryEnergyCap_pos
      target n B A (etaKick n r expansion)
  have hentry : ∀ z ∈ good,
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E := by
    intro z hz
    have hzFull : z ∈ fullEntryEvent n r B A W H :=
      (target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz).1 |>
          mem_initializationPostKickAnalyticCurveNetGoodEvent |>.1
    have hdirect := fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_directEnergyCap
      target B A W H (etaKick n r expansion) etaInfinity hB hA z hzFull
    dsimp only [E, fullEntryPositiveDirectPostEntryEnergyCap]
    linarith
  have hbudget : ∀ z ∈ good,
      4 * E * etaInfinity *
          initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity
            nmu epsilon z ≤ (3 * rho / 4) ^ 2 := by
    intro z hz
    exact initializedMMNNPaperHorizon_budget_of_nonneg_entry_le_and_paperStoppedRadius
      target (etaKick n r expansion) etaInfinity E nmu epsilon z
        ((initializedPopulationGradientRun target
          (etaKick n r expansion) etaInfinity z).postEntryLossTrace_nonneg 0)
        (hentry z hz) hE hepsilon hInfinity hnmu hstepBudget
        (by simpa only [E] using hlogBudget)
  apply target.initializedMMNNStoppedRegionCertificate_of_analyticCurveNetSafeCore
    hn hr hN expansion B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure scale cutoff etaInfinity E rho nmu epsilon alpha beta
      hB hA hW hH hstep hepsilonNet hscoreRadius hsourceRadiusPos
      hscoreFailure hshellFailure hsourceRadius hscoreMargin hcenteredEnergy hlower
      hscale hcutoff hexpansion hInfinity hKick hnmu hrate hepsilon
      (paperStoppedRadius_nonneg E epsilon nmu) halpha hbeta hbeta_lt_one hreach
      hscore hshell hparametrixBudget (by simpa only [rho, E] using htransport)
      (by simpa only [rho, E] using hplStrength) hentry hbudget _ _
  · intro z hz
    have hzFull : z ∈ fullEntryEvent n r B A W H :=
      (target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz).1 |>
          mem_initializationPostKickAnalyticCurveNetGoodEvent |>.1
    apply fullEntryEvent_candidateMargin_of_postEntryTangentCap
      target B A W H (etaKick n r expansion) etaInfinity E rho hB hA hW
        hInfinity hKick z hzFull hE.le (paperStoppedRadius_nonneg E epsilon nmu)
    exact fullEntryPostEntryTangentMargin_of_manuscriptBudget_and_widthCalibration
      target B A W (etaKick n r expansion) etaInfinity E rho nmu epsilon hE.le
        hInfinity z (hbudget z hz) (by simpa only [good, rho, E] using hwidth z hz)
  · intro _ _ t _
    exact fullEntryManuscriptBudgetCurvatureSchedule
      target B A W (etaKick n r expansion) etaInfinity rho hB hA hInfinity hKick
        (paperStoppedRadius_nonneg E epsilon nmu)
        (by simpa only [rho, E] using hcurvature) t

end RealTrigPolynomial

end

end MMNNTrain
