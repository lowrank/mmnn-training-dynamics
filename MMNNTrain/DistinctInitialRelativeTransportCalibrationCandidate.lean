import MMNNTrain.InitializationFullEntryCanonicalDistinctInitialHighShellHitting

/-!
Concrete scalar calibration for the distinct initial and stopped-ball relative
residual errors.  This is deterministic bookkeeping only: the source shell
and the residual lower shell still require their separate probability bounds.
-/

namespace MMNNTrain

noncomputable section

/-- A half-sized initial relative defect transports to the moving relative
defect if the entry residual ceiling has a `3 / 2` slack and the movement
allowance consumes at most one twelfth of the moving error budget. -/
theorem halfInitialRelativeError_transport_of_ceiling_and_movement
    (relativeError residualCeiling residualFloor movement : ℝ)
    (hrelativeError_nonneg : 0 ≤ relativeError) (hrelativeError_le_one : relativeError ≤ 1)
    (hceiling : residualCeiling ≤ 3 * residualFloor / 2)
    (hmovement_nonneg : 0 ≤ movement)
    (hmovement : 12 * movement ≤ relativeError * residualFloor) :
    relativeError / 2 * residualCeiling + 2 * movement ≤
      relativeError * (residualFloor - movement) := by
  have hscaled := mul_le_mul_of_nonneg_left hceiling (by positivity : 0 ≤ relativeError / 2)
  have hremaining : relativeError * movement ≤ movement := by
    nlinarith [mul_nonneg hmovement_nonneg (show 0 ≤ 1 - relativeError by linarith)]
  nlinarith

/-- An independently scaled initial relative defect transports to the moving
defect when its ceiling charge and the stopped-ball movement charge consume
separate halves of the moving residual budget.  This is the flexible version
needed when the initial `L²` ceiling grows with width. -/
theorem initialRelativeError_transport_of_ceiling_and_movement
    (relativeError initialRelativeError residualCeiling residualFloor movement : ℝ)
    (hrelativeError_nonneg : 0 ≤ relativeError) (hrelativeError_le_one : relativeError ≤ 1)
    (hmovement_nonneg : 0 ≤ movement)
    (hceilingBudget : 2 * initialRelativeError * residualCeiling ≤ relativeError * residualFloor)
    (hmovementBudget : 6 * movement ≤ relativeError * residualFloor) :
    initialRelativeError * residualCeiling + 2 * movement ≤
      relativeError * (residualFloor - movement) := by
  have hrelativeMovement : relativeError * movement ≤ movement := by
    nlinarith [mul_nonneg hmovement_nonneg (show 0 ≤ 1 - relativeError by linarith)]
  have hceilingHalf : initialRelativeError * residualCeiling ≤
      relativeError * residualFloor / 2 := by
    nlinarith
  have hmovementHalf : 2 * movement + relativeError * movement ≤
      relativeError * residualFloor / 2 := by
    nlinarith
  nlinarith

namespace RealTrigPolynomial

/-- The preceding calibration in the exact full-entry stopped-ball variables.
It supplies the transport premise with `initialRelativeError = relativeError / 2`. -/
theorem fullEntry_halfInitialRelativeError_transport_of_ceiling_and_movement
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W residualFloor etaKick rho relativeError : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError_le_one : relativeError ≤ 1)
    (hradius : 0 ≤ etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
      3 * rho / 4)
    (hceiling : B + (n : ℝ) * A + target.coefficientSum ≤ 3 * residualFloor / 2)
    (hmovement : 12 * fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) ≤
        relativeError * residualFloor) :
    relativeError / 2 * (B + (n : ℝ) * A + target.coefficientSum) +
        2 * fullEntryResidualL2StoppedBallMovementCap n r A W
          (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4) ≤
      relativeError *
        (residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W
          (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)) := by
  apply halfInitialRelativeError_transport_of_ceiling_and_movement
    relativeError (B + (n : ℝ) * A + target.coefficientSum) residualFloor
      (fullEntryResidualL2StoppedBallMovementCap n r A W
        (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4))
  · exact hrelativeError_nonneg
  · exact hrelativeError_le_one
  · exact hceiling
  · unfold fullEntryResidualL2StoppedBallMovementCap
    positivity
  · exact hmovement

end RealTrigPolynomial

end

end MMNNTrain
