import MMNNTrain.InitializationFullEntryManuscriptBudgetSchedule
import MMNNTrain.InitializationFullEntryPostEntryEnergy
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellHitting
import MMNNTrain.InitializationPaperStoppedRadiusBudget

/-!
The finite four-charge stopping closure with the manuscript's canonical
entry-energy cap and stopped radius.  This is still an eventwise theorem: the
remaining hypotheses are fixed scalar schedule tests, not adaptive trajectory
assumptions.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- On the four-charge event, the canonical full-entry energy cap and stopped
radius supply the entry-energy and finite-prefix budget automatically. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_canonicalHitting
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hfirst_kick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (hbudget_step : etaInfinity * nmu ≤ 1 / 4)
    (hbudget_log : 1 / 2 ≤
      Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon))
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4)))
    (hmargin : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hpl_scale : nmu ≤ initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
      target n r B W fullRadius complementRadius expansion d beta
        (3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4))
    (hstep_margin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W (etaKick n r expansion)
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) *
          fullEntryPostEntryEnergyCap target n B A) ≤
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 10) ^ 2)
    (hstable : 2 * etaInfinity *
      initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion
          (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) ≤ 1)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius) :
    HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z) := by
  let E := fullEntryPostEntryEnergyCap target n B A
  let rho := paperStoppedRadius E epsilon nmu
  by_cases hcaptured : initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      epsilon
  · exact ⟨0, Nat.zero_le _, hcaptured⟩
  have hz_full : z ∈ fullEntryEvent n r B A W H := hz.1.1.1.1
  have hentry_upper : initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      E := by
    dsimp only [E]
    exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
      target B A W H (etaKick n r expansion) etaInfinity hB hA hW hetaInfinity
        hetaInfinity_lt_kick z hz_full hfirst_kick
  have hentry_above : epsilon <
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 :=
    lt_of_not_ge hcaptured
  have henergy : 0 < E :=
    lt_of_lt_of_le (lt_trans hepsilon hentry_above) hentry_upper
  have hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2 := by
    exact initializedMMNNPaperHorizon_budget_of_entry_le_and_paperStoppedRadius
      target (etaKick n r expansion) etaInfinity E nmu epsilon z hentry_upper
        hentry_above henergy hepsilon hetaInfinity hnmu
        hbudget_step (by simpa only [E] using hbudget_log)
  have hrho : 0 ≤ rho := paperStoppedRadius_nonneg E epsilon nmu
  have hstep_margin' : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0) rho * E) ≤
        (rho / 10) ^ 2 := by
    apply fullEntryEvent_candidateMargin_of_postEntryTangentCap
      target B A W H (etaKick n r expansion) etaInfinity E rho hB hA hW hetaInfinity
        hetaInfinity_lt_kick z hz_full (by positivity) hrho
    simpa only [E, rho] using hstep_margin
  apply initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_captureBy_paperHorizon
    target hn B A W H strictTau expansion fullRadius complementRadius hd
    delta sourceTau highRadius amplitudeRadius residualFloor alpha beta etaInfinity E rho nmu
      epsilon
    hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity hetaInfinity_lt_kick
    hrho hnmu hrate hepsilon
  · simpa only [E, rho] using hinitial_budget
  · simpa only [E, rho] using htransport
  · exact hmargin
  · simpa only [E, rho] using hpl_scale
  · exact hz
  · exact hhighFull
  · exact hentry_upper
  · exact hbudget
  · exact hstep_margin'
  · intro t ht
    simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallCurvature, E, rho]
      using
      fullEntryManuscriptBudgetCurvatureSchedule
        target B A W (etaKick n r expansion) etaInfinity rho hB hA hetaInfinity
          hetaInfinity_lt_kick hrho
          (by simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallCurvature,
            E, rho] using hstable) t

/-- The canonical stopped-radius selector supplies the purely scalar
step/rate/stability controls for the finite-horizon hitting bridge.  The
first-kick curvature, PL margin, transport, and high-shell event hypotheses
remain explicit because shrinking the post-entry step cannot prove them. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_canonicalHitting_of_canonicalStepControls
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hkick : 0 < etaKick n r expansion) (hnmu : 0 < nmu)
    (henergy_centered : 0 < target.centeredTargetL2Energy)
    (hepsilon : 0 < epsilon)
    (hfirst_kick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (hbudget_log : 1 / 2 ≤
      Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon))
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4)))
    (hmargin : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hpl_scale : nmu ≤ initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
      target n r B W fullRadius complementRadius expansion d beta
        (3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius) :
    ∃ etaInfinity : ℝ, 0 < etaInfinity ∧
      HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z) := by
  have henergy := fullEntryPostEntryEnergyCap_pos_of_centeredTargetL2Energy_pos
    target n B A hB hA henergy_centered
  obtain ⟨etaInfinity, hetaInfinity, hetaInfinity_lt_kick, hrate, hbudget_step,
      hstep_margin, hstable, _hRpos⟩ :=
    exists_etaInfinity_initializationPostKickStrictReferenceHighShell_canonicalStepControls
      target B A W expansion (fullEntryPostEntryEnergyCap target n B A) nmu epsilon
      hB hA hkick hnmu henergy hepsilon hbudget_log
  refine ⟨etaInfinity, hetaInfinity, ?_⟩
  exact initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_canonicalHitting
    target hn B A W H strictTau expansion fullRadius complementRadius hd
    delta sourceTau highRadius amplitudeRadius residualFloor alpha beta etaInfinity nmu epsilon
    hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity
    hetaInfinity_lt_kick hnmu hrate hepsilon hfirst_kick hbudget_step hbudget_log
    hinitial_budget htransport hmargin hpl_scale hstep_margin hstable hz hhighFull

/-- The synchronized high-shell event has one deterministic stopped-radius
budget, including samples captured at time zero. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_canonicalPaperHorizonBudget
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion fullRadius complementRadius : ℝ)
    (delta sourceTau highRadius amplitudeRadius residualFloor d : ℝ)
    (etaInfinity nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hetaInfinity : 0 < etaInfinity)
    (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hepsilon : 0 < epsilon)
    (hfirst_kick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (hbudget_step : etaInfinity * nmu ≤ 1 / 4)
    (hbudget_log : 1 / 2 ≤
      Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d) :
    4 * fullEntryPostEntryEnergyCap target n B A * etaInfinity *
        initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
      (3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4) ^ 2 := by
  apply initializedMMNNPaperHorizon_budget_of_nonneg_entry_le_and_paperStoppedRadius
    target (etaKick n r expansion) etaInfinity
      (fullEntryPostEntryEnergyCap target n B A) nmu epsilon z
  · exact initializedMMNNPostEntryLoss_nonneg target (etaKick n r expansion) etaInfinity z 0
  · exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
      target B A W H (etaKick n r expansion) etaInfinity hB hA hW hetaInfinity
      hetaInfinity_lt_kick z hz.1.1.1.1.1 hfirst_kick
  · have hlog_pos : 0 < Real.log
        (2 * fullEntryPostEntryEnergyCap target n B A / epsilon) :=
      lt_of_lt_of_le (by norm_num) hbudget_log
    have harg : 0 ≤ 2 * fullEntryPostEntryEnergyCap target n B A / epsilon := by
      unfold fullEntryPostEntryEnergyCap
      positivity
    have harg_gt : 1 < 2 * fullEntryPostEntryEnergyCap target n B A / epsilon :=
      (Real.log_pos_iff harg).1 hlog_pos
    have hmul : epsilon < 2 * fullEntryPostEntryEnergyCap target n B A :=
      by simpa using (lt_div_iff₀ hepsilon).mp harg_gt
    nlinarith
  · exact hepsilon
  · exact hetaInfinity
  · exact hnmu
  · exact hbudget_step
  · exact hbudget_log

end RealTrigPolynomial

end

end MMNNTrain
