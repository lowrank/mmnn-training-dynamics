import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetPrefix

/-!
The full-entry finite manuscript-budget descent prefix feeds the existing
initialized stopped-prefix first-hitting theorem without a second induction.
-/

namespace MMNNTrain

noncomputable section

/-- Full entry and the manuscript prefix assumptions give the exact
paper-horizon capture once the residual-local PL input is available. -/
theorem
    fullEntryEvent_initializedPopulationGradientRun_captureBy_paperHorizon_of_manuscriptBudget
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
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        rho * E) ≤ (rho / 10) ^ 2)
    (hstable : ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      learningRate etaKick etaInfinity (t + 1) *
        populationLossLineUniformCurvatureQuadraticConstant n
          (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
            (n : ℝ) * (A + (etaKick * Real.sqrt
              (fullEntryGradientNormSqCap target n r B A W) + rho)) + target.coefficientSum)
          (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
          ((r : ℝ) * W ^ 2) ≤ 1)
    (hplSucc : ∀ (t : ℕ), t + 1 <
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z →
      initializedMMNNPostEntryDistance target etaKick etaInfinity z (t + 1) ≤ 3 * rho / 4 →
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z (t + 1)) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) := by
  apply initializedMMNNPostEntry_captureBy_paperHorizon_of_local_tail_and_entry_alternative
    target etaKick etaInfinity nmu epsilon z E (3 * rho / 4)
  · exact hInfinity
  · exact hKick
  · exact hnmu
  · exact hrate
  · exact hepsilon
  · exact hentry
  · nlinarith
  · exact hbudget
  · exact hentryAlternative
  · intro t ht _
    exact fullEntryManuscriptBudgetPrefix
      target B A W H etaKick etaInfinity E rho hB hA hW hInfinity hKick z hz
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) hentry hrho hbudget
      hmargin hstable t ht
  · exact hplSucc

alias fullEntryManuscriptBudgetHitting :=
  fullEntryEvent_initializedPopulationGradientRun_captureBy_paperHorizon_of_manuscriptBudget

end

end MMNNTrain
