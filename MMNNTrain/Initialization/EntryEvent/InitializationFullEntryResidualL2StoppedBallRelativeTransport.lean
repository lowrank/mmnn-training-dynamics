import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryResidualL2StoppedBallMovement
import MMNNTrain.Initialization.EntryKick.Reference.InitializationFirstKickLowerResidualPL
import MMNNTrain.Model.Target.TargetL2Finite

/-!
Transport the residual's target-projection ratio from a decoded full-entry
initialization to a trainable stopped ball.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The deterministic normalized-residual movement cap on a full-entry
trainable stopped ball. -/
def fullEntryResidualL2StoppedBallMovementCap (n r : ℕ) (A W radius : ℝ) : ℝ :=
  radius + ((n : ℝ) * radius +
    (n : ℝ) * A * ((r : ℝ) * W * ((n : ℝ) + 1) * radius))

namespace RealTrigPolynomial

/-- Full entry turns the pointwise residual envelope into an initial normalized
`L²` residual ceiling. -/
theorem fullEntryEvent_norm_decodedInitialization_residualL2_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤ B + (n : ℝ) * A + target.coefficientSum := by
  let residualCap : ℝ := B + (n : ℝ) * A + target.coefficientSum
  have hresidualCap : 0 ≤ residualCap := by
    dsimp only [residualCap]
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  rw [residualL2, Lp.norm_toLp]
  have hbound := eLpNorm_le_of_ae_bound (p := (2 : ENNReal))
    (μ := normalizedIntervalMeasure)
    (f := residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    (Filter.Eventually.of_forall fun x ↦ by
      change |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x| ≤
        residualCap
      simpa only [residualCap] using
        fullEntryEvent_abs_decodedInitialization_residual_le B A W H hB hA z hz target x)
  have hright :
      (normalizedIntervalMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ *
        ENNReal.ofReal residualCap).toReal = residualCap := by
    rw [normalizedIntervalMeasure_univ]
    simp [ENNReal.toReal_ofReal hresidualCap]
  change (eLpNorm (residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    2 normalizedIntervalMeasure).toReal ≤ residualCap
  rw [← hright]
  apply (ENNReal.toReal_le_toReal
    (residualMemLpTwo (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval).eLpNorm_ne_top (by
        rw [normalizedIntervalMeasure_univ]
        simp)).mpr
  exact hbound

/-- Orthogonal target-projection defect is two-Lipschitz in normalized `L²`. -/
theorem norm_sub_targetL2StarProjection_le_add_two_norm_sub
    (target : RealTrigPolynomial) (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖f - target.targetL2StarProjection f‖ ≤
      ‖g - target.targetL2StarProjection g‖ + 2 * ‖f - g‖ := by
  have hsplit :
      f - target.targetL2StarProjection f =
        (g - target.targetL2StarProjection g) +
          ((f - g) - target.targetL2StarProjection (f - g)) := by
    rw [map_sub]
    abel
  rw [hsplit]
  calc
    ‖(g - target.targetL2StarProjection g) +
        ((f - g) - target.targetL2StarProjection (f - g))‖ ≤
        ‖g - target.targetL2StarProjection g‖ +
          ‖(f - g) - target.targetL2StarProjection (f - g)‖ := norm_add_le _ _
    _ ≤ ‖g - target.targetL2StarProjection g‖ +
          (‖f - g‖ + ‖target.targetL2StarProjection (f - g)‖) := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ ‖g - target.targetL2StarProjection g‖ + (‖f - g‖ + ‖f - g‖) := by
      gcongr
      exact target.norm_targetL2StarProjection_apply_le (f - g)
    _ = ‖g - target.targetL2StarProjection g‖ + 2 * ‖f - g‖ := by ring

/-- Full entry turns the stopped-ball parameter displacement into the named
normalized-residual movement cap. -/
theorem fullEntryEvent_norm_sub_residualL2_le_movementCap_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius : ℝ) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius)
    (target : RealTrigPolynomial) :
    ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval‖ ≤
      fullEntryResidualL2StoppedBallMovementCap n r A W radius := by
  simpa only [fullEntryResidualL2StoppedBallMovementCap] using
    fullEntryEvent_norm_sub_residualL2_le_of_trainableEuclideanDistance_le
      B A W H radius hW z hz parameters hball target

/-- An initial residual floor loses at most the named movement cap on the
full-entry stopped ball. -/
theorem fullEntryEvent_residualL2_norm_lower_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius residualFloor : ℝ) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial)
    (hfloor : residualFloor ≤
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        (RealTrigPolynomial.continuous_eval target)‖)
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius)
    :
    residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W radius ≤
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ := by
  have hmovement :=
    fullEntryEvent_norm_sub_residualL2_le_movementCap_of_trainableEuclideanDistance_le
      B A W H radius hW z hz parameters hball target
  have hmovementRev :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval -
        residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ ≤
        fullEntryResidualL2StoppedBallMovementCap n r A W radius := by
    rw [norm_sub_rev]
    exact hmovement
  have htriangle :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval -
          residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ +
          ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ := by
    calc
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ =
          ‖(residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval -
            residualL2 (decodeInitialization z).1 parameters target.continuous_eval) +
            residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ := by
        rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

/-- An initial target-projection ratio persists on the full-entry stopped ball
when the displayed floor/ceiling scalar comparison holds. -/
theorem fullEntryEvent_relativeTargetProjectionResidual_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius residualFloor residualCeiling alpha beta : ℝ)
    (hW : 0 ≤ W) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial)
    (hfloor : residualFloor ≤
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        (RealTrigPolynomial.continuous_eval target)‖)
    (hceiling :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        (RealTrigPolynomial.continuous_eval target)‖ ≤ residualCeiling)
    (hinitial :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          (RealTrigPolynomial.continuous_eval target) -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            (RealTrigPolynomial.continuous_eval target))‖ ≤
        alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          (RealTrigPolynomial.continuous_eval target)‖)
    (hscalar :
      alpha * residualCeiling +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W radius ≤
        beta * (residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W radius))
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius)
    :
    ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
      beta * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ := by
  have hmovement :=
    fullEntryEvent_norm_sub_residualL2_le_movementCap_of_trainableEuclideanDistance_le
      B A W H radius hW z hz parameters hball target
  have hdefect := target.norm_sub_targetL2StarProjection_le_add_two_norm_sub
    (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)
    (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
  have hlower := fullEntryEvent_residualL2_norm_lower_of_trainableEuclideanDistance_le
    B A W H radius residualFloor hW z hz target hfloor parameters hball
  calc
    ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ +
          2 * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
            residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval‖ := hdefect
    _ ≤ ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W radius := by
      gcongr
    _ ≤ alpha *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W radius := by
      exact add_le_add_left hinitial _
    _ ≤ alpha * residualCeiling +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W radius := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hceiling halpha) _
    _ ≤ beta * (residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W radius) :=
      hscalar
    _ ≤ beta * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ :=
      mul_le_mul_of_nonneg_left hlower hbeta

/-- On the initialized lower shell, the shell floor supplies the initial
floor needed for stopped-ball relative-residual transport. -/
theorem initializationFullEntryResidualL2LowerShellEvent_relativeTargetProjectionResidual
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor radius residualCeiling alpha beta : ℝ)
    (hW : 0 ≤ W) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (hceiling :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ residualCeiling)
    (hinitial :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
        alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (hscalar :
      alpha * residualCeiling +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W radius ≤
        beta * (residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W radius))
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius) :
    ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
      beta * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ := by
  exact fullEntryEvent_relativeTargetProjectionResidual_of_trainableEuclideanDistance_le
    B A W H radius residualFloor residualCeiling alpha beta hW halpha hbeta z hz.1 target hz.2
      hceiling hinitial hscalar parameters hball

/-- Full entry supplies the residual ceiling in the lower-shell stopped-ball
relative-residual transport theorem. -/
theorem initializationLowerShell_relativeTargetProjectionResidual_of_fullEntryCap
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor radius alpha beta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (hinitial :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
        alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (hscalar :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W radius ≤
        beta * (residualFloor - fullEntryResidualL2StoppedBallMovementCap n r A W radius))
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius) :
    ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
      beta * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ := by
  exact initializationFullEntryResidualL2LowerShellEvent_relativeTargetProjectionResidual
    target B A W H residualFloor radius (B + (n : ℝ) * A + target.coefficientSum) alpha beta
      hW halpha hbeta z hz
      (fullEntryEvent_norm_decodedInitialization_residualL2_le B A W H hB hA z hz.1 target)
      hinitial hscalar parameters hball

end RealTrigPolynomial

end

end MMNNTrain
