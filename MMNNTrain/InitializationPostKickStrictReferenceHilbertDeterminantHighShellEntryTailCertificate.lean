import MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalHitting
import MMNNTrain.InitializedEntryTailMainTheorem

/-!
The synchronized strict-reference event packaged as the exact initialized
entry/tail certificate used by the first-hitting theorem.  This file only
assembles already-verified entry-PL and scheduled-tail bridges; it does not
invent a probability or candidate-ball estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The synchronized Hilbert/determinant high-shell event supplies the exact
initialized entry-tail certificate once the displayed scalar and candidate
ball conditions are available. -/
noncomputable def initializedMMNNEntryTailCertificate_of_hilbertDeterminantHighShellGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta radius etaInfinity epsilon : ℝ)
    (hepsilon : 0 < epsilon) (hpl_pos : 0 <
      initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius)
    (failure : ℝ) (hfailure : 0 ≤ failure)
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
    (hradius : 0 ≤ radius)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius)))
    (hcurvature : 0 ≤ initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
      target n r B A W expansion radius)
    (hstability : 2 * etaInfinity *
      initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion radius ≤ 1)
    (hrate : etaInfinity *
      initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius / 2 ≤ 1)
    (hbarrier : 2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius) ≤
      initializationPostKickReferenceDeterminantMargin
          target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 -
        2 * beta)
    (hcandidate : ∀ z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d, ∀ t : ℕ, ∀ s ∈ Set.Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryCandidateSegment t s) ≤ radius) :
    InitializedMMNNEntryTailCertificate (n := n) (r := r) target (etaKick n r expansion) etaInfinity
      (initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion radius)
      (initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius) epsilon := by
  have hconstant :=
    initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant_nonneg_of_margin_barrier
      target n r B W fullRadius complementRadius expansion d beta radius hbarrier
  refine {
    good := initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d
    failure := ENNReal.ofReal failure
    good_probability := one_sub_ofReal_le_measure_of_one_sub_le_measureReal
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) _
      hfailure hgood
    epsilon_pos := hepsilon
    nmu_pos := hpl_pos
    entry := ?_
    tail := ?_ }
  · intro z hz
    right
    have hentry := initializedMMNNPostEntry_pl_zero_of_hilbertDeterminantHighShellGoodEvent_of_calibration
      target hn B A W H strictTau expansion fullRadius complementRadius hd
      delta sourceTau highRadius amplitudeRadius residualFloor beta etaInfinity
      hB hA hW hH hdelta hsourceTau hbeta hbeta_lt_one
      (le_of_lt (lt_trans hetaInfinity hetaInfinity_lt_kick)) hhigh_budget hceiling hmovement
      hmargin hz
    have hle := initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant_le_entryCoefficient
      target n r B W fullRadius complementRadius expansion d beta radius hW hradius
    have hloss := initializedMMNNPostEntryLoss_nonneg target (etaKick n r expansion)
      etaInfinity z 0
    calc
      initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
          target n r B W fullRadius complementRadius expansion d beta radius *
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
          (n : ℝ) * (2 * (initializationPostKickReferenceDeterminantMargin
            target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 - 2 * beta)) *
            initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 :=
        mul_le_mul_of_nonneg_right hle hloss
      _ ≤ initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := hentry
  · intro z hz
    exact initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_scheduledTail
      target hn B A W H strictTau expansion fullRadius complementRadius hd
      delta sourceTau highRadius amplitudeRadius residualFloor alpha beta radius etaInfinity
      hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity
      hetaInfinity_lt_kick hradius hinitial_budget htransport
      hmargin.le hcurvature hstability hrate hconstant hz (hcandidate z hz)

end RealTrigPolynomial

end

end MMNNTrain
