import MMNNTrain.InitializationPostKickRefinedSafeCoreDirectionalRegularityHeadline
import MMNNTrain.InitializationPostKickCanonicalGaussianComponentTails
import MMNNTrain.InitializationFullEntryGaussianBudgetNonneg

/-!
# Directional-regularity refined headline with canonical Gaussian field control

This adapter combines the stopped-ball directional second-variation route with
the canonical Gaussian sharp-field estimate.  The strict-high and
actual/reference comparison tails are supplied by the existing global
full-entry and source-output tails, rather than retained as localized inputs.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

theorem measureReal_refinedSafeCoreDirectionalCanonicalGaussianHeadline_lower
    {n r d L netN derivativeN strictM : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hnetN : 0 < netN)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (B A W H step epsilonNet scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure derivativeFailure nodeBound energyBound kickBound
      etaInfinity nmu epsilon alpha regularityBound : ℝ)
    (sourceHorizon : ℕ) (strictTau covarianceBound : ℝ)
    (hcovarianceBound : 0 < covarianceBound)
    (strictShell : Set (InitializationCoordinate n r → ℝ))
    (strictDimensionBound strictCovarianceError : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) strictM strictTau
        (sharpEntryReferenceRidge covarianceBound)
        (Real.sqrt_pos.2 hcovarianceBound) strictShell
        strictDimensionBound strictCovarianceError)
    (fullRadius complementRadius : ℝ)
    (environmentShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (environmentShellFailure fullSourceFailure complementFailure : ℝ)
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
    (hregularityBound : 0 ≤ regularityBound)
    (hstable : 2 * etaInfinity * regularityBound ≤ 1)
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
              regularityBound * trainableNormSq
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
    (hsmall : covarianceBound ≤ 1 / 64)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap
        target (etaKick n r expansion))
    (htau : 0 < strictTau)
    (henvironmentShell : MeasurableSet environmentShell)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high)‖ ≤ covarianceBound)
    (henvironmentShellFailure : 0 ≤ environmentShellFailure)
    (hfullSourceFailure : 0 ≤ fullSourceFailure)
    (hcomplementFailure : 0 ≤ complementFailure)
    (henvironmentShellTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          {z | initializationActualStrictEnvironmentHigh
            (n := n) (r := r) strictM strictTau z ∉ environmentShell} ≤
        ENNReal.ofReal environmentShellFailure)
    (hfullSourceTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent
            n r fullRadius) ≤ ENNReal.ofReal fullSourceFailure)
    (hcomplementTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent
            n r strictM strictTau complementRadius) ≤
        ENNReal.ofReal complementFailure)
    (hcomponentBudget :
      (fullRadius + complementRadius) / strictTau + (2 / 3 : ℝ) +
        ((n : ℝ) * A) * ((r : ℝ) * W *
          (Real.sqrt (r : ℝ) * |expansion| *
            (2 * complementRadius *
              (B + target.coefficientSum +
                2 * (fullRadius + complementRadius) + complementRadius)))) ≤ 3 / 4)
    (hBsharp : B ≤ 1 / 8)
    (hpopulationNorm : populationNormSq target.eval = 1)
    (hcorrections : |etaKick n r expansion| * ((n : ℝ) + 1) *
      (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8)
    (hhorizon : paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon) :
    let fieldFailure := initializationCanonicalGaussianFieldFailureCharge
      environmentShellFailure (fullSourceFailure + complementFailure)
      (fullEntryGaussianFailureBudget n r B A W H +
        fullSourceFailure + complementFailure) covarianceBound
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
  let fullEntryFailure := fullEntryGaussianFailureBudget n r B A W H
  let fieldFailure := initializationCanonicalGaussianFieldFailureCharge
    environmentShellFailure (fullSourceFailure + complementFailure)
      (fullEntryFailure + fullSourceFailure + complementFailure) covarianceBound
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hfullEntryFailure : 0 ≤ fullEntryFailure := by
    simpa only [fullEntryFailure] using
      fullEntryGaussianFailureBudget_nonneg n r B A W H
  have hfullEntryReal : μ.real (fullEntryEvent n r B A W H)ᶜ ≤
      fullEntryFailure := by
    have hgood := initialization_fullEntry_measure_lower_bound_calibrated
      n r hB hA hW hH
    have hsum : μ.real (fullEntryEvent n r B A W H) +
        μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
    dsimp only [μ, fullEntryFailure] at hgood hsum ⊢
    linarith
  have hfullEntryTail : μ (fullEntryEvent n r B A W H)ᶜ ≤
      ENNReal.ofReal fullEntryFailure := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hfullEntryReal
  have hfieldTail :
      μ.real (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
        target n r (etaKick n r expansion) (3 / 4)) ≤ fieldFailure := by
    simpa only [μ, fieldFailure, fullEntryFailure] using
      target.measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_canonicalGaussian_of_sourceTails
        covarianceBound hcovarianceBound hsmall expansion condition hreference hn htau
          B A W H fullRadius complementRadius hA hW environmentShell henvironmentShell
          hcovariance environmentShellFailure fullEntryFailure fullSourceFailure
          complementFailure henvironmentShellFailure hfullEntryFailure hfullSourceFailure
          hcomplementFailure henvironmentShellTail hfullEntryTail hfullSourceTail
          hcomplementTail hcomponentBudget
  simpa only [fieldFailure, fullEntryFailure] using
    target.measureReal_refinedSafeCoreDirectHeadline_lower_of_directionalRegularity
      hn hr hnetN expansion B A W H step epsilonNet scoreRadius residualFloor
        sourceRadius scoreFailure shellFailure derivativeFailure nodeBound energyBound
        kickBound etaInfinity nmu epsilon alpha regularityBound fieldFailure sourceHorizon
        hB hA hW hH hepsilonNet hscoreRadius hsourceRadiusPos hscoreFailure
        hshellFailure hderivativeFailure halpha hsourceRadius hscoreMargin hInfinity hKick
        hnmu hrate hepsilon hstepBudget hlogBudget hscore hshell hderivativeTail
        hregularityBound hstable hregularity hpl hfieldTail hBsharp hpopulationNorm
        hcorrections hhorizon

end RealTrigPolynomial

end

end MMNNTrain
