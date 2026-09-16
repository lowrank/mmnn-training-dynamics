import MMNNTrain.InitializationConstantModeProjectedResidual
import MMNNTrain.InitializationTargetProjectionSourceEvent
import MMNNTrain.TargetConstantModeProjection

/-!
Transfer from the standard target-projection event to the constant-mode event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A sufficiently accurate target projection transfers to a relative
constant-mode projection estimate when the target space is one-dimensional. -/
theorem norm_sub_constantModeProjection_le_of_targetProjection_relative
    (target : RealTrigPolynomial) (henergy : target.centeredTargetL2Energy = 0)
    (f : Lp ℝ 2 normalizedIntervalMeasure) {epsilon lambda : ℝ}
    (hlambda : 0 < lambda)
    (hbudget : epsilon ≤ (lambda / 4) * (1 - epsilon))
    (hrelative : ‖f - target.targetL2StarProjection f‖ ≤ epsilon * ‖f‖) :
    ‖f - constantModeProjection f‖ ≤
      (lambda / 4) * ‖constantModeProjection f‖ := by
  rw [target.targetL2StarProjection_eq_constantModeProjection_of_centeredTargetL2Energy_eq_zero
    henergy] at hrelative
  have htriangle : ‖f‖ ≤ ‖constantModeProjection f‖ +
      ‖f - constantModeProjection f‖ := by
    calc
      ‖f‖ = ‖constantModeProjection f + (f - constantModeProjection f)‖ := by
        congr 1
        abel
      _ ≤ _ := norm_add_le _ _
  have herror : ‖f - constantModeProjection f‖ ≤ epsilon * ‖f‖ := by
    simpa only [constantModeProjection] using hrelative
  have htriangle' : ‖f‖ ≤ ‖constantModeProjection f‖ + epsilon * ‖f‖ :=
    htriangle.trans (add_le_add (le_refl _) herror)
  have hdominance : (1 - epsilon) * ‖f‖ ≤ ‖constantModeProjection f‖ := by
    linarith
  have hscale : 0 ≤ lambda / 4 := by positivity
  calc
    ‖f - constantModeProjection f‖ ≤ epsilon * ‖f‖ := herror
    _ ≤ ((lambda / 4) * (1 - epsilon)) * ‖f‖ :=
      mul_le_mul_of_nonneg_right hbudget (norm_nonneg _)
    _ = (lambda / 4) * ((1 - epsilon) * ‖f‖) := by ring
    _ ≤ (lambda / 4) * ‖constantModeProjection f‖ :=
      mul_le_mul_of_nonneg_left hdominance hscale

/-- In the constant-target case, the standard target-projection event avoids
the canonical constant-mode residual bad event under the displayed budget. -/
theorem mem_compl_constantModeProjectedResidualBadEvent_of_targetProjectionRelative
    (target : RealTrigPolynomial) {n r : ℕ} (henergy : target.centeredTargetL2Energy = 0)
    (z : InitializationCoordinate n r → ℝ) {epsilon lambda : ℝ}
    (hlambda : 0 < lambda)
    (hbudget : epsilon ≤ (lambda / 4) * (1 - epsilon))
    (hz : z ∈ initialTargetProjectionRelativeResidualEvent target (n := n) (r := r) epsilon) :
    z ∉ initializationConstantModeProjectedResidualBadEvent target n r lambda := by
  let f := residualL2 (decodeInitialization z).1 (decodeInitialization z).2
    target.continuous_eval
  change ‖f - target.targetL2StarProjection f‖ ≤ epsilon * ‖f‖ at hz
  have hgood := target.norm_sub_constantModeProjection_le_of_targetProjection_relative
    henergy f hlambda hbudget hz
  change ¬ (lambda / 4) * ‖constantModeProjection f‖ <
    ‖f - constantModeProjection f‖
  exact not_lt_of_ge hgood

end RealTrigPolynomial

end

end MMNNTrain
