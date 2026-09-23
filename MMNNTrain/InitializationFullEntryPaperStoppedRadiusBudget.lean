import MMNNTrain.InitializationFullEntryPostEntryEnergy
import MMNNTrain.InitializationPaperStoppedRadiusBudget

/-!
# Canonical stopped-radius budget on full entry

The deterministic full-entry energy cap and `paperStoppedRadius` discharge the
samplewise stopped-prefix radius budget, including the branch already captured
at entry.
-/

namespace MMNNTrain

noncomputable section

/-- On full entry, the canonical entry-energy cap and paper stopped radius
give the radius budget without a separate eventwise hypothesis. -/
theorem fullEntryEvent_initializedMMNNPaperHorizon_budget_of_paperStoppedRadius
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hepsilon : 0 < epsilon)
    (hfirstKick : etaKick *
      fullEntryCandidateCurvatureCap target n r B A W etaKick ≤ 1)
    (hstep : etaInfinity * nmu ≤ 1 / 4)
    (hlog : 1 / 2 ≤ Real.log
      (2 * fullEntryPostEntryEnergyCap target n B A / epsilon))
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    4 * fullEntryPostEntryEnergyCap target n B A * etaInfinity *
        initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
      (3 * paperStoppedRadius
        (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4) ^ 2 := by
  let E := fullEntryPostEntryEnergyCap target n B A
  have hE : 0 < E := by
    dsimp only [E]
    exact fullEntryPostEntryEnergyCap_pos_of_centeredTargetL2Energy_pos
      target n B A hB hA hcenteredEnergy
  have hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E := by
    dsimp only [E]
    exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
      target B A W H etaKick etaInfinity hB hA hW hInfinity hKick z hz hfirstKick
  have hentryNonneg :
      0 ≤ initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 := by
    exact (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryLossTrace_nonneg 0
  exact initializedMMNNPaperHorizon_budget_of_nonneg_entry_le_and_paperStoppedRadius
    target etaKick etaInfinity E nmu epsilon z hentryNonneg hentry hE hepsilon
      hInfinity hnmu hstep (by simpa only [E] using hlog)

end

end MMNNTrain
