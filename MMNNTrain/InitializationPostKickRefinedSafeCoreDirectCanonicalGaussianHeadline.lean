import MMNNTrain.InitializationPostKickRefinedSafeCoreDirectHeadline
import MMNNTrain.InitializationPostKickAnalyticCurveNetSafeCoreCanonicalGaussianHeadline

/-!
# Direct refined headline with canonical Gaussian sharp-entry schedule

The direct-energy refined certificate and all of its dynamics assumptions are
unchanged.  The aggregate sharp-field tail is replaced by the localized
environment, strict-high, and comparison-error tails, while the independent
reference component is closed by the canonical square-root-ridge schedule.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

theorem measureReal_refinedSafeCoreDirectCanonicalGaussianHeadline_lower
    {n r d L netN derivativeN : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hnetN : 0 < netN) (hderivativeN : 0 < derivativeN)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure derivativeFailure nodeBound energyBound kickBound
      scale U cutoff etaInfinity nmu epsilon alpha beta : ℝ)
    (sourceHorizon strictM : ℕ) (strictTau covarianceBound : ℝ)
    (hcovarianceBound : 0 < covarianceBound)
    (strictShell : Set (InitializationCoordinate n r → ℝ))
    (strictDimensionBound strictCovarianceError : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) strictM strictTau
        (sharpEntryReferenceRidge covarianceBound) (Real.sqrt_pos.2 hcovarianceBound)
        strictShell strictDimensionBound strictCovarianceError)
    (highRadius errorRadius : ℝ)
    (environmentShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (environmentShellFailure strictHighFieldFailure comparisonErrorFailure : ℝ)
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
          (initializationPostKickAnalyticCurveNetCoreChordUpper target n r B A W H expansion)
          (Real.sqrt (r : ℝ) * C) (2 * Real.sqrt (r : ℝ) * C)
          scale U cutoff 1 0 ≤ target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          (initializationPostKickAnalyticCurveNetCoreChordLower n r H expansion scoreRadius)
          (initializationPostKickAnalyticCurveNetCoreChordUpper target n r B A W H expansion)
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
          scale cutoff
          (3 * paperStoppedRadius
            (fullEntryPositiveDirectPostEntryEnergyCap
              target n B A (etaKick n r expansion)) epsilon nmu / 4)
          beta hr hlower
          (show 0 ≤ initializationPostKickAnalyticCurveNetCoreChordUpper
            target n r B A W H expansion by
              dsimp only [initializationPostKickAnalyticCurveNetCoreChordUpper]; positivity)
          hscale hcutoff hm.2.2.2.1 hm.2.2.2.2)
    (hstepBudget : etaInfinity * nmu ≤ 1 / 4)
    (hlogBudget : 1 / 2 ≤ Real.log
      (2 * fullEntryPositiveDirectPostEntryEnergyCap
        target n B A (etaKick n r expansion) / epsilon))
    (hwidth : ∀ z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L netN B A W H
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
        ((r : ℝ) * W ^ 2) ≤ 1)
    (hsmall : covarianceBound ≤ 1 / 64)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap
        target (etaKick n r expansion))
    (hcomponentBudget : highRadius + (2 / 3 : ℝ) + errorRadius ≤ 3 / 4)
    (henvironmentShell : MeasurableSet environmentShell)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high)‖ ≤ covarianceBound)
    (henvironmentShellFailure : 0 ≤ environmentShellFailure)
    (hstrictHighFieldFailure : 0 ≤ strictHighFieldFailure)
    (hcomparisonErrorFailure : 0 ≤ comparisonErrorFailure)
    (henvironmentShellTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | initializationActualStrictEnvironmentHigh
          (n := n) (r := r) strictM strictTau z ∉ environmentShell} ≤
        ENNReal.ofReal environmentShellFailure)
    (hstrictHighFieldTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | highRadius <
          ‖initializationPostFirstKickOutputStrictHighField target
            (M := strictM) (etaKick n r expansion) strictTau z‖} ∩
          {z | initializationActualStrictEnvironmentHigh
            (n := n) (r := r) strictM strictTau z ∈ environmentShell}) ≤
        ENNReal.ofReal strictHighFieldFailure)
    (hcomparisonErrorTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | errorRadius <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ∩
          {z | initializationActualStrictEnvironmentHigh
            (n := n) (r := r) strictM strictTau z ∈ environmentShell}) ≤
        ENNReal.ofReal comparisonErrorFailure)
    (hBsharp : B ≤ 1 / 8)
    (hpopulationNorm : populationNormSq target.eval = 1)
    (hcorrections : |etaKick n r expansion| * ((n : ℝ) + 1) *
      (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8)
    (hhorizon : paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon) :
    1 - ((fullEntryGaussianFailureBudget n r B A W H +
          postKickAnalyticCurveNetFailureBudget n r d L netN epsilonNet +
          scoreFailure + shellFailure + (1 / 3 : ℝ) / sourceRadius ^ 2) +
        derivativeFailure +
        (fullEntryGaussianFailureBudget n r B A W H +
          initializationCanonicalGaussianFieldFailureCharge environmentShellFailure
            strictHighFieldFailure comparisonErrorFailure covarianceBound)) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNHeadlineEnergyCapEvent target
            (etaKick n r expansion) etaInfinity 2 ∩
          (initializedMMNNHeadlineHittingEvent target
              (etaKick n r expansion) etaInfinity epsilon sourceHorizon ∩
            initializedMMNNHeadlineGeometricEvent target
              (etaKick n r expansion) etaInfinity nmu epsilon)) := by
  let fieldFailure := initializationCanonicalGaussianFieldFailureCharge
    environmentShellFailure strictHighFieldFailure comparisonErrorFailure covarianceBound
  have hfieldTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n r (etaKick n r expansion) (3 / 4)) ≤ fieldFailure := by
    simpa only [fieldFailure] using
      target.measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_canonicalGaussian
        covarianceBound hcovarianceBound hsmall condition hreference hn highRadius errorRadius
          hcomponentBudget environmentShell henvironmentShell hcovariance environmentShellFailure
          strictHighFieldFailure comparisonErrorFailure henvironmentShellFailure
          hstrictHighFieldFailure hcomparisonErrorFailure henvironmentShellTail
          hstrictHighFieldTail hcomparisonErrorTail
  simpa only [fieldFailure] using
    target.measureReal_refinedSafeCoreDirectHeadline_lower
      hn hr hnetN hderivativeN expansion B A W H step epsilonNet scoreRadius residualFloor
        sourceRadius scoreFailure shellFailure derivativeFailure nodeBound energyBound kickBound
        scale U cutoff etaInfinity nmu epsilon alpha beta fieldFailure sourceHorizon hB hA hW hH
        hstep hepsilonNet hscoreRadius hsourceRadiusPos hscoreFailure hshellFailure
        hderivativeFailure hsourceRadius hscoreMargin hcenteredEnergy hlower hscale hU hcutoff
        h2cutoff hwindow hexpansion hInfinity hKick hnmu hrate hepsilon halpha hbeta hbeta_lt_one
        hreach hscore hshell hderivativeTail hcap hlocalCalibration hconstantRadius hcenteredRadius
        hoperator htransport hplStrength hstepBudget hlogBudget hwidth hcurvature hfieldTail
        hBsharp hpopulationNorm hcorrections hhorizon

end RealTrigPolynomial

end

end MMNNTrain
