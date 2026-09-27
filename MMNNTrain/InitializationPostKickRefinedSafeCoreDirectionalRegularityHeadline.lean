import MMNNTrain.InitializationStoppedRegionDirectionalRegularityCertificate
import MMNNTrain.InitializationPostKickRefinedSafeCoreAnalyticHeadline
import MMNNTrain.InitializationPostKickAnalyticCurveNetSafeCoreDirectEnergyCanonicalBudget
import MMNNTrain.InitializationPostKickNormalizedSharpEntryAdapter

/-!
# Refined direct headline from manuscript ball regularity

This is the dynamics-facing form of the refined headline.  It uses the direct
first-update energy and stopped-radius schedules, but consumes the exact
candidate-line consequence of a loss-Hessian bound on the stopped ball.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

theorem measureReal_refinedSafeCoreDirectHeadline_lower_of_directionalRegularity
    {n r d L netN derivativeN : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hnetN : 0 < netN)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure derivativeFailure nodeBound energyBound kickBound
      etaInfinity nmu epsilon alpha lossCurvature fieldFailure : ℝ)
    (sourceHorizon : ℕ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilonNet : 0 ≤ epsilonNet) (hscoreRadius : 0 ≤ scoreRadius)
    (hsourceRadiusPos : 0 < sourceRadius)
    (hscoreFailure : 0 ≤ scoreFailure) (hshellFailure : 0 ≤ shellFailure)
    (hderivativeFailure : 0 ≤ derivativeFailure)
    (halpha : 0 ≤ alpha) (hsourceRadius : sourceRadius ≤ alpha * residualFloor)
    (hscoreMargin : 0 ≤
      Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon)
    (hstepBudget : etaInfinity * nmu ≤ 1 / 4)
    (hlogBudget : 1 / 2 ≤ Real.log
      (2 * fullEntryPositiveDirectPostEntryEnergyCap
        target n B A (etaKick n r expansion) / epsilon))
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
    (hcurvature : 0 ≤ lossCurvature)
    (hstable : 2 * etaInfinity * lossCurvature ≤ 1)
    (hregularity :
      let E := fullEntryPositiveDirectPostEntryEnergyCap
        target n B A (etaKick n r expansion)
      let rho := paperStoppedRadius E epsilon nmu
      let core := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L netN B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius
      let refined := initializationPostFirstKickRefinedSecondDerivativeGoodEvent
        n r derivativeN target expansion nodeBound energyBound kickBound
      ∀ z ∈ core ∩ refined,
        ∀ t < initializedMMNNPaperHorizon target (etaKick n r expansion)
          etaInfinity nmu epsilon z,
          initializedMMNNPostEntryDistance target (etaKick n r expansion)
            etaInfinity z t ≤ 3 * rho / 4 →
          initializedMMNNPostEntryLoss target (etaKick n r expansion)
            etaInfinity z t ≤ E →
          ∀ u ∈ Icc (-learningRate (etaKick n r expansion) etaInfinity (t + 1)) 0,
            populationLossLineSecondVariationAlong (decodeInitialization z).1
              ((initializedPopulationGradientRun target
                (etaKick n r expansion) etaInfinity z).postEntryTrajectory t)
              (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target
                  (etaKick n r expansion) etaInfinity z).postEntryTrajectory t)
                target.eval) target.eval u ≤
              lossCurvature * trainableNormSq
                (populationGradient (decodeInitialization z).1
                  ((initializedPopulationGradientRun target
                    (etaKick n r expansion) etaInfinity z).postEntryTrajectory t)
                  target.eval))
    (hpl :
      let E := fullEntryPositiveDirectPostEntryEnergyCap
        target n B A (etaKick n r expansion)
      let rho := paperStoppedRadius E epsilon nmu
      let core := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
        n r d L netN B A W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step epsilonNet scoreRadius
              residualFloor sourceRadius
      let refined := initializationPostFirstKickRefinedSecondDerivativeGoodEvent
        n r derivativeN target expansion nodeBound energyBound kickBound
      ∀ z ∈ core ∩ refined,
        ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
          ((initializedPopulationGradientRun target
            (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
          target.eval (3 * rho / 4) nmu)
    (hfieldTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n r (etaKick n r expansion) (3 / 4)) ≤ fieldFailure)
    (hBsharp : B ≤ 1 / 8)
    (hpopulationNorm : populationNormSq target.eval = 1)
    (hcorrections : |etaKick n r expansion| * ((n : ℝ) + 1) *
      (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8)
    (hhorizon : paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon) :
    1 - ((fullEntryGaussianFailureBudget n r B A W H +
          postKickAnalyticCurveNetFailureBudget n r d L netN epsilonNet +
          scoreFailure + shellFailure + (1 / 3 : ℝ) / sourceRadius ^ 2) +
        derivativeFailure +
        (fullEntryGaussianFailureBudget n r B A W H + fieldFailure)) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNHeadlineEnergyCapEvent target
            (etaKick n r expansion) etaInfinity 2 ∩
          (initializedMMNNHeadlineHittingEvent target
              (etaKick n r expansion) etaInfinity epsilon sourceHorizon ∩
            initializedMMNNHeadlineGeometricEvent target
              (etaKick n r expansion) etaInfinity nmu epsilon)) := by
  let E := fullEntryPositiveDirectPostEntryEnergyCap
    target n B A (etaKick n r expansion)
  let rho := paperStoppedRadius E epsilon nmu
  let core := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n r d L netN B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion) step epsilonNet scoreRadius residualFloor sourceRadius
  let refined := initializationPostFirstKickRefinedSecondDerivativeGoodEvent
    n r derivativeN target expansion nodeBound energyBound kickBound
  let good := core ∩ refined
  let coreFailure := fullEntryGaussianFailureBudget n r B A W H +
    postKickAnalyticCurveNetFailureBudget n r d L netN epsilonNet +
      scoreFailure + shellFailure + (1 / 3 : ℝ) / sourceRadius ^ 2
  let failure := coreFailure + derivativeFailure
  have hE : 0 < E := by
    dsimp only [E]
    exact fullEntryPositiveDirectPostEntryEnergyCap_pos target n B A (etaKick n r expansion)
  have hrho : 0 ≤ rho := by
    dsimp only [rho]
    exact paperStoppedRadius_nonneg E epsilon nmu
  have hradius : 0 ≤ 3 * rho / 4 := by positivity
  have hcore : 1 - coreFailure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real core := by
    simpa only [core, coreFailure] using
      target.measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower
        hn hr hnetN hB hA hW hH hepsilonNet hsourceRadiusPos hscore hshell
  have hgood : 1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real good := by
    have hinter := measureReal_inter_compl_lower_of_measure_le
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) core refinedᶜ hcore
        (by simpa only [refined] using hderivativeTail)
    simpa only [good, failure, compl_compl, sub_sub] using hinter
  have hentryUpper : ∀ z ∈ good,
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E := by
    intro z hz
    have hzFull : z ∈ fullEntryEvent n r B A W H :=
      (target.mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
        hn hB hA hW hscoreRadius halpha hsourceRadius hscoreMargin hz.1).1 |>
          mem_initializationPostKickAnalyticCurveNetGoodEvent |>.1
    have hdirect := fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_directEnergyCap
      target B A W H (etaKick n r expansion) etaInfinity hB hA z hzFull
    dsimp only [E, fullEntryPositiveDirectPostEntryEnergyCap]
    linarith
  have hbudget : ∀ z ∈ good,
      4 * E * etaInfinity *
          initializedMMNNPaperHorizon target (etaKick n r expansion)
            etaInfinity nmu epsilon z ≤ (3 * rho / 4) ^ 2 := by
    intro z hz
    exact initializedMMNNPaperHorizon_budget_of_nonneg_entry_le_and_paperStoppedRadius
      target (etaKick n r expansion) etaInfinity E nmu epsilon z
        ((initializedPopulationGradientRun target
          (etaKick n r expansion) etaInfinity z).postEntryLossTrace_nonneg 0)
        (hentryUpper z hz) hE hepsilon hInfinity hnmu hstepBudget
        (by simpa only [E] using hlogBudget)
  let certificate := initializedMMNNStoppedRegionCertificate_of_goodEventDirectionalRegularity
    target good failure (etaKick n r expansion) etaInfinity E (3 * rho / 4)
      nmu epsilon lossCurvature
      (by dsimp only [failure, coreFailure, fullEntryGaussianFailureBudget,
        postKickAnalyticCurveNetFailureBudget]; positivity)
      hgood hInfinity hKick hnmu hrate hepsilon hradius hcurvature hstable
      hentryUpper hbudget
      (by
        intro z hz
        exact initializedMMNNPostEntry_entryAlternative_of_productTangentKernelEnergyLowerOnBall
          target (etaKick n r expansion) etaInfinity epsilon (3 * rho / 4) nmu z
            hradius (by simpa only [good, core, refined, E, rho] using hpl z hz))
      (by simpa only [good, core, refined, E, rho] using hregularity)
      (by simpa only [good, core, refined, E, rho] using hpl)
  let sharpEntry := initializationPostKickSharpEntryEnergyGoodEvent
    target n r B A W H (etaKick n r expansion)
  have hsharpTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real sharpEntryᶜ ≤
        fullEntryGaussianFailureBudget n r B A W H + fieldFailure := by
    simpa only [sharpEntry] using
      measureReal_initializationPostKickSharpEntryEnergyGoodEvent_compl_le
        target B A W H (etaKick n r expansion) fieldFailure hB hA hW hH hfieldTail
  apply target.measureReal_headline_lower_of_intersectedCoreCertificate_sharpEntry
    (etaKick n r expansion) etaInfinity nmu epsilon certificate core refined sharpEntry
      coreFailure derivativeFailure (fullEntryGaussianFailureBudget n r B A W H + fieldFailure)
  · rfl
  · exact hcore
  · simpa only [refined] using hderivativeTail
  · exact hsharpTail
  · intro z hz
    have htargetNorm : ‖target.evalL2‖ ≤ 1 := by
      rw [target.norm_evalL2_eq_one_of_populationNormSq_eq_one hpopulationNorm]
    exact initializedMMNNPostEntryLoss_zero_le_two_of_mem_sharpEntryEnergyGoodEvent_normalized
      target hn B A W H (etaKick n r expansion) etaInfinity hBsharp htargetNorm
        hcorrections
        (by simpa only [sharpEntry] using hz)
  · exact hhorizon

end RealTrigPolynomial

end

end MMNNTrain
