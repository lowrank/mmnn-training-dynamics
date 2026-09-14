import MMNNTrain.InitializationFullEntryResidualL2StoppedBallRelativeTransport

/-!
The stopped-ball transport requires a strictly better initial relative error
than the relative error used on the moving ball.  This file records the short
scalar obstruction behind that distinction.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- If the same relative error is used before and after transport, the
transport scalar inequality forces the movement allowance to vanish. -/
theorem sameRelativeError_transport_forces_zero_movement
    (relativeError residualCeiling residualFloor movement : ℝ)
    (hrelativeError : 0 ≤ relativeError) (hfloor : residualFloor ≤ residualCeiling)
    (hmovement : 0 ≤ movement)
    (htransport : relativeError * residualCeiling + 2 * movement ≤
      relativeError * (residualFloor - movement)) :
    movement = 0 := by
  have hscaled : relativeError * residualFloor ≤ relativeError * residualCeiling :=
    mul_le_mul_of_nonneg_left hfloor hrelativeError
  nlinarith

/-- With nonnegative full-entry amplitude and weight caps, every positive
stopped-ball radius gives a positive residual movement allowance. -/
theorem fullEntryResidualL2StoppedBallMovementCap_pos_of_pos
    (n r : ℕ) (A W radius : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hradius : 0 < radius) :
    0 < fullEntryResidualL2StoppedBallMovementCap n r A W radius := by
  unfold fullEntryResidualL2StoppedBallMovementCap
  have htail : 0 ≤ (n : ℝ) * radius +
      (n : ℝ) * A * ((r : ℝ) * W * ((n : ℝ) + 1) * radius) := by
    positivity
  linarith

namespace RealTrigPolynomial

/-- A positive-radius full-entry lower shell cannot meet the stopped-ball
transport inequality when its initial and moving relative errors coincide. -/
theorem not_sameRelativeError_fullEntryStoppedBallTransport
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor radius relativeError : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hradius : 0 < radius)
    (hrelativeError : 0 ≤ relativeError)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (htransport :
      relativeError * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W radius ≤
        relativeError *
          (residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W radius)) :
    False := by
  have hceiling :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ B + (n : ℝ) * A + target.coefficientSum :=
    fullEntryEvent_norm_decodedInitialization_residualL2_le B A W H hB hA z hz.1 target
  have hfloor : residualFloor ≤ B + (n : ℝ) * A + target.coefficientSum :=
    hz.2.trans hceiling
  have hmovement :
      fullEntryResidualL2StoppedBallMovementCap n r A W radius = 0 :=
    sameRelativeError_transport_forces_zero_movement relativeError
      (B + (n : ℝ) * A + target.coefficientSum) residualFloor
      (fullEntryResidualL2StoppedBallMovementCap n r A W radius)
      hrelativeError hfloor
      (fullEntryResidualL2StoppedBallMovementCap_pos_of_pos n r A W radius hA hW hradius).le
      htransport
  exact
    (fullEntryResidualL2StoppedBallMovementCap_pos_of_pos n r A W radius hA hW hradius).ne'
    hmovement

end RealTrigPolynomial

end

end MMNNTrain
