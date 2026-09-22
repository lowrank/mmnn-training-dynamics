import MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalHitting
import MMNNTrain.InitializationSelectedStoppedRateControls

/-!
The selected logarithmic rate schedule inserted into the synchronized
Hilbert/determinant high-shell hitting bridge.

This module removes the four scalar rate premises already supplied by the
selected exponent ledger.  It deliberately leaves the first-kick curvature,
transport, determinant margin, PL scale, and stopped-ball stability estimates
explicit.
-/

namespace MMNNTrain

open Filter Set

noncomputable section

namespace RealTrigPolynomial

/-- Eventually, the manuscript's selected post-entry rate supplies all scalar
rate controls in the synchronized canonical hitting theorem. -/
theorem eventually_selectedRate_hilbertDeterminantHighShell_canonicalHitting
    (target : RealTrigPolynomial) {r : ℕ}
    (expansion Kanc Q lambda deltaExp zeta : ℝ)
    (hr : 0 < r) (hexpansion : 0 < expansion)
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdeltaExp : 0 < deltaExp) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ)
      (B A W H strictTau fullRadius complementRadius d : ℝ)
      (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ),
      0 ≤ d → 0 ≤ B → 0 ≤ A → 0 ≤ W → 0 ≤ H →
      0 < delta → 0 < sourceTau → 0 ≤ alpha → 0 ≤ beta → beta < 1 →
      etaKick n r expansion *
          fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1 →
      1 / 2 ≤ Real.log
        (2 * fullEntryPostEntryEnergyCap target n B A /
          logarithmicTailTolerance n zeta) →
      highRadius + (delta + sourceTau) * amplitudeRadius ≤ alpha * residualFloor →
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A)
                (logarithmicTailTolerance n zeta)
                ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A)
                (logarithmicTailTolerance n zeta)
                ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 4)) →
      0 ≤ initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d →
      (n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)) ≤
        initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
          target n r B W fullRadius complementRadius expansion d beta
            (3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A)
              (logarithmicTailTolerance n zeta)
              ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 4) →
      4 * (etaInfinity n (selectedStepExponent Kanc deltaExp)) ^ 2 *
        (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W (etaKick n r expansion)
          (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A)
            (logarithmicTailTolerance n zeta)
            ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))) *
            fullEntryPostEntryEnergyCap target n B A) ≤
          (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A)
            (logarithmicTailTolerance n zeta)
            ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 10) ^ 2 →
      2 * etaInfinity n (selectedStepExponent Kanc deltaExp) *
        initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
          target n r B A W expansion
            (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A)
              (logarithmicTailTolerance n zeta)
              ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))) ≤ 1 →
      ∀ z : InitializationCoordinate n r → ℝ,
        z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
          target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
            amplitudeRadius residualFloor d →
        HitsBy
          (initializedMMNNPostEntryLoss target (etaKick n r expansion)
            (etaInfinity n (selectedStepExponent Kanc deltaExp)) z)
          (logarithmicTailTolerance n zeta)
          (initializedMMNNPaperHorizon target (etaKick n r expansion)
            (etaInfinity n (selectedStepExponent Kanc deltaExp))
            ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))
            (logarithmicTailTolerance n zeta) z) := by
  filter_upwards [eventually_selected_stopped_rate_controls
    expansion Kanc Q lambda deltaExp hr hexpansion hKanc hQ hlambda hdeltaExp] with
    n hcontrols
  rcases hcontrols with ⟨hn, hetaInfinity, hetaInfinity_lt_kick, hnmu, hrate,
    hbudgetStep⟩
  intro M B A W H strictTau fullRadius complementRadius d delta sourceTau highRadius
    amplitudeRadius residualFloor alpha beta hd hB hA hW hH hdelta hsourceTau halpha hbeta
    hbeta_lt_one hfirstKick hbudgetLog hinitialBudget htransport hmargin hplScale hstepMargin
    hstable z hz
  exact
    initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_canonicalHitting
      target (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) B A W H strictTau expansion fullRadius
      complementRadius hd delta sourceTau highRadius amplitudeRadius residualFloor alpha beta
      (etaInfinity n (selectedStepExponent Kanc deltaExp))
      ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))
      (logarithmicTailTolerance n zeta) hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      hetaInfinity hetaInfinity_lt_kick hnmu hrate (logarithmicTailTolerance_pos hn zeta)
      hfirstKick hbudgetStep hbudgetLog hinitialBudget htransport hmargin hplScale hstepMargin
      hstable hz

end RealTrigPolynomial

end

end MMNNTrain
