import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetCoreStoppedRegionCertificate
import MMNNTrain.Initialization.Trajectory.InitializationStoppedRegionCanonicalBudget

/-!
# Canonical scalar budget on the analytic-net core event

The standard full-entry energy, tangent-margin, and curvature-schedule lemmas
discharge the corresponding eventwise fields of the core stopped-region
certificate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Core-good-event certificate with the canonical full-entry scalar budget.
The remaining stopped-dynamics inputs are the first-kick, horizon, width, and
twice-limit curvature inequalities. -/
noncomputable def initializedMMNNStoppedRegionCertificate_of_analyticCurveNetCoreCanonicalBudget
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure scale cutoff etaInfinity rho nmu epsilon alpha beta : ℝ)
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
    (hfirstKick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (hbudget : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      4 * fullEntryPostEntryEnergyCap target n B A * etaInfinity *
          initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity
            nmu epsilon z ≤ (3 * rho / 4) ^ 2)
    (hwidth : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L N B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius,
      225 * etaInfinity *
          fullEntryPostEntryTangentDiagonalCap target n r B A W
            (etaKick n r expansion) rho ≤
        2 * initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity
          nmu epsilon z)
    (hcurvature : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A +
            (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
          target.coefficientSum)
        (A + (etaKick n r expansion *
          Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target (etaKick n r expansion) etaInfinity nmu epsilon := by
  let good := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n r d L N B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion) step epsilonNet scoreRadius residualFloor sourceRadius
  apply target.initializedMMNNStoppedRegionCertificate_of_analyticCurveNetCore
    hn hr hN expansion B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure scale cutoff etaInfinity
      (fullEntryPostEntryEnergyCap target n B A) rho nmu epsilon alpha beta
      hB hA hW hH hstep hepsilonNet hscoreRadius hsourceRadiusPos
      hscoreFailure hshellFailure hsourceRadius hscoreMargin hcenteredEnergy hlower
      hscale hcutoff hexpansion hInfinity hKick hnmu hrate hepsilon hrho halpha hbeta
      hbeta_lt_one hreach hscore hshell hparametrixPositive hparametrixBudget
      htransport hplStrength _ hbudget _ _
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
    apply fullEntryEvent_candidateMargin_of_postEntryTangentCap
      target B A W H (etaKick n r expansion) etaInfinity
        (fullEntryPostEntryEnergyCap target n B A) rho hB hA hW hInfinity hKick z hzFull
    · unfold fullEntryPostEntryEnergyCap
      positivity
    · exact hrho
    · exact fullEntryPostEntryTangentMargin_of_manuscriptBudget_and_widthCalibration
        target B A W (etaKick n r expansion) etaInfinity
          (fullEntryPostEntryEnergyCap target n B A) rho nmu epsilon
          (by unfold fullEntryPostEntryEnergyCap; positivity) hInfinity z
          (hbudget z hz) (hwidth z hz)
  · intro _ _ t _
    exact fullEntryManuscriptBudgetCurvatureSchedule
      target B A W (etaKick n r expansion) etaInfinity rho hB hA hInfinity hKick hrho
        hcurvature t

end RealTrigPolynomial

end

end MMNNTrain
