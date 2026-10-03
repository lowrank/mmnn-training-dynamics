import MMNNTrain.Model.Target.TargetCenteredSpanRiesz

/-!
The exact weighted Euclidean norm identity for the centered two-coordinate
target synthesis.  This is deterministic `L²` geometry only, with no
covariance, ridge, or quantitative energy lower bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The squared `L²` norm of centered target synthesis is the diagonal
weighted Euclidean coefficient energy. -/
theorem inner_centeredTargetL2Synthesis_self_eq
    (target : RealTrigPolynomial) (a b : ℝ) :
    inner ℝ (target.centeredTargetL2Synthesis a b)
      (target.centeredTargetL2Synthesis a b) =
        a ^ 2 + b ^ 2 * target.centeredTargetL2Energy := by
  unfold centeredTargetL2Synthesis
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  rw [inner_oneL2_self_eq_one,
    target.inner_oneL2_centeredTargetL2_eq_zero,
    target.inner_centeredTargetL2_oneL2_eq_zero]
  change a * (a * 1 + b * 0) +
      b * (a * 0 + b * inner ℝ target.centeredTargetL2 target.centeredTargetL2) =
        a ^ 2 + b ^ 2 * target.centeredTargetL2Energy
  rw [show inner ℝ target.centeredTargetL2 target.centeredTargetL2 =
    target.centeredTargetL2Energy by rfl]
  ring

/-- Equivalent norm-squared form of the exact centered-coordinate identity. -/
theorem norm_sq_centeredTargetL2Synthesis_eq
    (target : RealTrigPolynomial) (a b : ℝ) :
    ‖target.centeredTargetL2Synthesis a b‖ ^ 2 =
      a ^ 2 + b ^ 2 * target.centeredTargetL2Energy := by
  rw [← real_inner_self_eq_norm_sq]
  exact target.inner_centeredTargetL2Synthesis_self_eq a b

end RealTrigPolynomial

end

end MMNNTrain
