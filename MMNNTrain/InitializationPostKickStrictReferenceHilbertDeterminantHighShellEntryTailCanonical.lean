import MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellEntryTailCertificate

/-!
The canonical scalar wrapper for the synchronized strict-reference
entry/tail certificate.

The input `nmu` controls the manuscript stopped radius.  The certificate's
actual PL parameter is the ballwise strict-reference coefficient at that
radius.  Selecting the post-entry step against that coefficient removes the
repeated `etaInfinity` and `nmu ≤ PL` premises from callers.  The probability
ledger, determinant barrier, transport inequalities, and candidate-ball
containment remain explicit; this wrapper therefore does not hide the
analytic event or dynamic part of the argument.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Select a positive post-entry step and package the synchronized
Hilbert/determinant high-shell event as the exact initialized entry/tail
certificate.  The selected step is calibrated against the strict-reference
ball PL coefficient itself, so the resulting certificate uses that coefficient
as its `nmu` field. -/
theorem exists_etaInfinity_initializedMMNNEntryTailCertificate_of_hilbertDeterminantHighShellGoodEvent_of_radiusControls
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (nmu epsilon failure : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
          target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
            amplitudeRadius residualFloor d))
    (hfailure : 0 ≤ failure)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hkick : 0 < etaKick n r expansion) (hnmu : 0 < nmu)
    (henergy_centered : 0 < target.centeredTargetL2Energy)
    (hepsilon : 0 < epsilon)
    (hbudget_log : 1 / 2 ≤
      Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon))
    (hhigh_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      (beta / 2) * residualFloor)
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (hceiling : B + (n : ℝ) * A + target.coefficientSum ≤ 3 * residualFloor / 2)
    (hmovement : 12 * fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ≤
        beta * residualFloor)
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu)))
    (hpl_pos : 0 < initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
      target n r B W fullRadius complementRadius expansion d beta
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu))
    (hbarrier : 2 * ((r : ℝ) * W * ((n : ℝ) + 1) *
      paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) ≤
      initializationPostKickReferenceDeterminantMargin
          target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 -
        2 * beta)
    (hcandidate : ∀ etaInfinity : ℝ, 0 < etaInfinity →
      etaInfinity < etaKick n r expansion →
      ∀ z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
        target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
          amplitudeRadius residualFloor d, ∀ t : ℕ, ∀ s ∈ Set.Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryCandidateSegment t s) ≤
          paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) :
    ∃ etaInfinity : ℝ, ∃ certificate : InitializedMMNNEntryTailCertificate (n := n) (r := r) target
        (etaKick n r expansion) etaInfinity
        (initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
          target n r B A W expansion
            (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu))
        (initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
          target n r B W fullRadius complementRadius expansion d beta
            (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu))
        epsilon, 0 < etaInfinity := by
  have henergy := fullEntryPostEntryEnergyCap_pos_of_centeredTargetL2Energy_pos
    target n B A hB hA henergy_centered
  have hlog : 0 < Real.log
      (2 * fullEntryPostEntryEnergyCap target n B A / epsilon) :=
    lt_of_lt_of_le (by norm_num) hbudget_log
  have hinside : 0 < 2 * fullEntryPostEntryEnergyCap target n B A / nmu *
      Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon) := by
    positivity
  have hRpos : 0 < paperStoppedRadius
      (fullEntryPostEntryEnergyCap target n B A) epsilon nmu := by
    unfold paperStoppedRadius
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 hinside)
  obtain ⟨etaInfinity, hetaInfinity, hetaInfinity_lt_kick, hrate, _hbudget_step,
      _hstep, hstable⟩ :=
    exists_etaInfinity_initializationPostKickStrictReferenceHighShell_stepControls
      target B A W expansion (fullEntryPostEntryEnergyCap target n B A)
      (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu)
      (initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta
          (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu))
      hB hA hkick hpl_pos henergy.le hRpos
  have hcurvature : 0 ≤
      initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion
          (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) := by
    simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallCurvature] using
      (fullEntryManuscriptBudgetCurvature_nonneg target B A W
        (etaKick n r expansion) etaInfinity
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu)
        hB hA hetaInfinity hetaInfinity_lt_kick hRpos.le)
  refine ⟨etaInfinity, ?_⟩
  refine ⟨?_, hetaInfinity⟩
  exact initializedMMNNEntryTailCertificate_of_hilbertDeterminantHighShellGoodEvent
    target hn B A W H strictTau expansion fullRadius complementRadius hd
    delta sourceTau highRadius amplitudeRadius residualFloor alpha beta
    (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu)
    etaInfinity epsilon hepsilon hpl_pos failure hfailure hgood hB hA hW hH
    hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity hetaInfinity_lt_kick
    hhigh_budget hinitial_budget hceiling hmovement hmargin hRpos.le htransport hcurvature
    hstable hrate hbarrier (fun z hz ↦ hcandidate etaInfinity hetaInfinity
      hetaInfinity_lt_kick z hz)

end RealTrigPolynomial

end

end MMNNTrain
