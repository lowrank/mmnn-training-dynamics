import MMNNTrain.DistinctInitialRelativeTransportCalibrationCandidate
import MMNNTrain.InitializationPostKickRelativeTargetResidualTransport
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellBridge

/-!
The direct-Taylor projected-high residual shell transferred to the literal
post-kick residual used by the strict-reference entry certificate.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The projected-high shell discharges the initial projection premise, and
the explicit full-entry movement ledger transfers it to the literal first
post-kick residual. -/
theorem fullEntryDirectTaylorHighResidualShell_hasInitializationPostKickRelativeTargetResidual
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (expansion etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hn : n ≠ 0)
    (hdelta : 0 < delta) (htau : 0 < tau) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hetaKick : 0 ≤ etaKick n r expansion)
    (hinitial_budget : highRadius + (delta + tau) * amplitudeRadius ≤ alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W))))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor) :
    HasInitializationPostKickRelativeTargetResidual target n r expansion beta z := by
  have hinitial_event : z ∈ initialTargetProjectionRelativeResidualEvent target alpha :=
    fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      target
      B A W H delta tau highRadius amplitudeRadius residualFloor alpha
      hH hW hn hdelta htau halpha hinitial_budget hz
  change
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval -
      target.targetL2StarProjection
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval)‖ ≤
      alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ at hinitial_event
  have hlower_shell : z ∈ initializationFullEntryResidualL2LowerShellEvent
      target B A W H residualFloor :=
    ⟨hz.1, hz.2.2.2⟩
  exact initializationLowerShell_hasInitializationPostKickRelativeTargetResidual
    target B A W H expansion etaInfinity residualFloor alpha beta hB hA hW hetaKick halpha hbeta
    z hlower_shell hinitial_event htransport

/-- On the intersection of the strict-reference determinant event and the
direct-Taylor high shell, a positive margin gives the actual post-entry
time-zero PL inequality without a separate residual hypothesis. -/
theorem fullEntryDirectTaylorHighResidualShell_initializedMMNNPostEntry_pl_zero_of_referenceDet
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ}
    (hzstrict : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H strictTau fullRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaKick : 0 ≤ etaKick n r expansion)
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W))))
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hzhigh : z ∈ fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
      highRadius amplitudeRadius residualFloor) :
    ((n : ℝ) *
      (2 * (initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 - 2 * beta))) *
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
  apply initializedMMNNPostEntry_pl_zero_of_referenceDetGoodEvent_relativeResidual_of_margin_pos
    target hn B A W H strictTau expansion fullRadius complementRadius hd hW hzstrict hhighFull
    beta etaInfinity
    hbeta hbeta_lt_one hmargin
  exact fullEntryDirectTaylorHighResidualShell_hasInitializationPostKickRelativeTargetResidual
    target B A W H delta sourceTau highRadius amplitudeRadius residualFloor alpha beta expansion
    etaInfinity hB hA hW hH hn hdelta hsourceTau halpha hbeta hetaKick hinitial_budget htransport
    hzhigh

/-- The standard half-initial-error calibration makes the projected-high
shell sufficient for the post-kick PL handoff.  It isolates the three scalar
conditions that a common width schedule must eventually establish. -/
theorem fullEntryDirectTaylorHighResidualShell_postEntry_pl_of_calibration
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ}
    (hzstrict : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H strictTau fullRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius)
    (delta sourceTau highRadius amplitudeRadius residualFloor beta etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1) (hetaKick : 0 ≤ etaKick n r expansion)
    (hhigh_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      (beta / 2) * residualFloor)
    (hceiling : B + (n : ℝ) * A + target.coefficientSum ≤ 3 * residualFloor / 2)
    (hmovement : 12 * fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ≤
        beta * residualFloor)
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hzhigh : z ∈ fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
      highRadius amplitudeRadius residualFloor) :
    ((n : ℝ) *
      (2 * (initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 - 2 * beta))) *
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
  have hbeta_le_one : beta ≤ 1 := by linarith
  have hmovement_nonneg : 0 ≤ fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) := by
    unfold fullEntryResidualL2StoppedBallMovementCap
    positivity
  have htransport := halfInitialRelativeError_transport_of_ceiling_and_movement beta
    (B + (n : ℝ) * A + target.coefficientSum) residualFloor
    (fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)))
    hbeta hbeta_le_one hceiling hmovement_nonneg hmovement
  exact fullEntryDirectTaylorHighResidualShell_initializedMMNNPostEntry_pl_zero_of_referenceDet
    target hn B A W H strictTau expansion fullRadius complementRadius hd hzstrict hhighFull
    delta sourceTau highRadius amplitudeRadius residualFloor (beta / 2) beta etaInfinity
    hB hA hW hH hdelta hsourceTau (by positivity) hbeta hbeta_lt_one hetaKick hhigh_budget
    htransport hmargin hzhigh

end RealTrigPolynomial

end

end MMNNTrain
