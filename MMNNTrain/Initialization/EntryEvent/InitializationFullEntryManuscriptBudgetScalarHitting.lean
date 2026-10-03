import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetHitting
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetSchedule
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryPostEntryTangentEnvelope

/-!
The full-entry manuscript-budget hitting bridge with its rate and tangent
conditions reduced to two explicit scalar calibrations.
-/

namespace MMNNTrain

noncomputable section

/-- The exact initialized paper-horizon capture follows from full entry, the
manuscript budget, two scalar calibrations, and residual-local PL. -/
theorem
    fullEntryEvent_initializedPopulationGradientRun_captureBy_paperHorizon_of_scalarManuscriptBudget
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity E rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hrho : 0 ≤ rho)
    (hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤ (3 * rho / 4) ^ 2)
    (hentryAlternative : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho * E) ≤
        (rho / 10) ^ 2)
    (hstable : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A +
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
          target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1)
    (hplSucc : ∀ (t : ℕ), t + 1 <
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z →
      initializedMMNNPostEntryDistance target etaKick etaInfinity z (t + 1) ≤ 3 * rho / 4 →
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z (t + 1)) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  have hentryRun : run.postEntryLossTrace 0 ≤ E := by
    simpa only [run, initializedMMNNPostEntryLoss] using hentry
  have hE : 0 ≤ E := run.postEntryLossTrace_nonneg 0 |>.trans hentryRun
  apply fullEntryManuscriptBudgetHitting
    target B A W H etaKick etaInfinity E rho nmu epsilon hB hA hW hInfinity hKick hnmu hrate
    hepsilon z hz hentry hrho hbudget hentryAlternative
  · exact fullEntryEvent_candidateMargin_of_postEntryTangentCap
      target B A W H etaKick etaInfinity E rho hB hA hW hInfinity hKick z hz hE hrho hmargin
  · intro t _
    exact fullEntryManuscriptBudgetCurvatureSchedule
      target B A W etaKick etaInfinity rho hB hA hInfinity hKick hrho hstable t
  · exact hplSucc

alias fullEntryScalarManuscriptBudgetHitting :=
  fullEntryEvent_initializedPopulationGradientRun_captureBy_paperHorizon_of_scalarManuscriptBudget

end

end MMNNTrain
