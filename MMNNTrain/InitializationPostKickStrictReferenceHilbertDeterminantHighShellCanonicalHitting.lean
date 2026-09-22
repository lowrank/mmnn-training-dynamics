import MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellCanonicalHitting
import MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShell

/-!
The canonical finite-horizon hitting bridge for the synchronized
Hilbert/determinant high-shell event.

The direct-Taylor canonical theorem already contains the finite stopped-ball
induction.  The synchronized event only has to discharge its high-source-field
premise; keeping this as a wrapper avoids duplicating that induction.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The synchronized high-shell event supplies the canonical paper-horizon
first-hitting conclusion without a separate high-field hypothesis. -/
theorem initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_canonicalHitting
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity)
    (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon)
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
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d) :
    HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z) := by
  apply initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_canonicalHitting
    target hn B A W H strictTau expansion fullRadius complementRadius hd
    delta sourceTau highRadius amplitudeRadius residualFloor alpha beta etaInfinity nmu epsilon
    hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity
    hetaInfinity_lt_kick hnmu hrate hepsilon hfirst_kick hbudget_step hbudget_log
    hinitial_budget htransport hmargin hpl_scale hstep_margin hstable hz.1
  exact norm_sourceInitialAmplitude_actualStrictHigh_le_of_hilbertDeterminantHighShellGoodEvent
    target B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
      amplitudeRadius residualFloor d hz

/-- A synchronized-event probability lower bound transfers to the actual
initialized paper-horizon hitting event by monotonicity. -/
theorem measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_hilbertDeterminantHighShellGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ}
    (delta sourceTau highRadius amplitudeRadius residualFloor : ℝ)
    (etaInfinity nmu epsilon failure : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
          target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
            amplitudeRadius residualFloor d))
    (hhitting : ∀ z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d,
      HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z)) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
          epsilon) := by
  calc
    1 - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
            target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
              amplitudeRadius residualFloor d) := hgood
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
            epsilon) := by
      apply measureReal_mono
      · intro z hz
        exact hhitting z hz
      · exact measure_ne_top _ _

/-- The canonical finite-horizon scalar conditions discharge the eventwise
first-hitting premise in the probability bridge.  The probability lower
bound itself remains an explicit input, so this theorem does not hide any
concentration or asymptotic calibration. -/
theorem measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_hilbertDeterminantHighShellGoodEvent_of_canonicalHitting
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity nmu epsilon failure : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
          target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
            amplitudeRadius residualFloor d))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity)
    (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon)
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
          (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) ≤ 1) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
          epsilon) := by
  apply measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_hilbertDeterminantHighShellGoodEvent
    target B A W H strictTau expansion fullRadius complementRadius delta sourceTau highRadius
    amplitudeRadius residualFloor (d := d) etaInfinity nmu epsilon failure hgood
  intro z hz
  exact initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_canonicalHitting
    target hn B A W H strictTau expansion fullRadius complementRadius hd
    delta sourceTau highRadius amplitudeRadius residualFloor alpha beta etaInfinity nmu epsilon
    hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity
    hetaInfinity_lt_kick hnmu hrate hepsilon hfirst_kick hbudget_step hbudget_log
    hinitial_budget htransport hmargin hpl_scale hstep_margin hstable hz

/-- The synchronized probability bridge with the canonical stopped-radius
step selected internally.  This is the event-to-hitting interface used by the
eventual schedule; the determinant margin, transport, PL scale, and first-kick
conditions remain explicit analytic inputs. -/
theorem exists_etaInfinity_measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_hilbertDeterminantHighShellGoodEvent_of_canonicalStepControls
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (nmu epsilon failure : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
          target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
            amplitudeRadius residualFloor d))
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
        (3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4)) :
    ∃ etaInfinity : ℝ, 0 < etaInfinity ∧
      1 - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
            epsilon) := by
  have henergy := fullEntryPostEntryEnergyCap_pos_of_centeredTargetL2Energy_pos
    target n B A hB hA henergy_centered
  obtain ⟨etaInfinity, hetaInfinity, hetaInfinity_lt_kick, hrate, hbudget_step,
      hstep_margin, hstable, _hRpos⟩ :=
    exists_etaInfinity_initializationPostKickStrictReferenceHighShell_canonicalStepControls
      target B A W expansion (fullEntryPostEntryEnergyCap target n B A) nmu epsilon
      hB hA hkick hnmu henergy hepsilon hbudget_log
  refine ⟨etaInfinity, hetaInfinity, ?_⟩
  exact measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_hilbertDeterminantHighShellGoodEvent_of_canonicalHitting
    target hn B A W H strictTau expansion fullRadius complementRadius hd
    delta sourceTau highRadius amplitudeRadius residualFloor alpha beta etaInfinity nmu epsilon failure
    hgood hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity
    hetaInfinity_lt_kick hnmu hrate hepsilon hfirst_kick hbudget_step hbudget_log
    hinitial_budget htransport hmargin hpl_scale hstep_margin hstable

/-/ The explicit exponential threshold used by the scalar schedule is enough
to discharge the logarithmic horizon premise of the preceding bridge.  This
keeps the displayed energy comparison at the final probability interface. -/
theorem exists_etaInfinity_measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_hilbertDeterminantHighShellGoodEvent_of_canonicalStepControls_of_explicitThreshold
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (nmu epsilon failure : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
          target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
            amplitudeRadius residualFloor d))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hkick : 0 < etaKick n r expansion) (hnmu : 0 < nmu)
    (henergy_centered : 0 < target.centeredTargetL2Energy)
    (hepsilon : 0 < epsilon)
    (hfirst_kick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (hthreshold : Real.exp (1 / 2 : ℝ) * epsilon ≤
      2 * fullEntryPostEntryEnergyCap target n B A)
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
        (3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4)) :
    ∃ etaInfinity : ℝ, 0 < etaInfinity ∧
      1 - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializedMMNNPaperFirstHittingEvent target (etaKick n r expansion) etaInfinity nmu
            epsilon) := by
  have henergy := fullEntryPostEntryEnergyCap_pos_of_centeredTargetL2Energy_pos
    target n B A hB hA henergy_centered
  have hbudget_log : 1 / 2 ≤
      Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon) :=
    logarithmic_budget_of_exp_half_mul_epsilon_le henergy hepsilon hthreshold
  exact exists_etaInfinity_measureReal_initializedMMNNPaperFirstHittingEvent_lower_of_hilbertDeterminantHighShellGoodEvent_of_canonicalStepControls
    target hn B A W H strictTau expansion fullRadius complementRadius hd
    delta sourceTau highRadius amplitudeRadius residualFloor alpha beta nmu epsilon failure
    hgood hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hkick hnmu
    henergy_centered hepsilon hfirst_kick hbudget_log hinitial_budget htransport hmargin hpl_scale

end RealTrigPolynomial

end

end MMNNTrain
