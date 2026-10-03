import MMNNTrain.Model.Target.TargetCenteredSynthesisNorm

/-!
Deterministic weighted-coordinate coercivity for the centered target
synthesis.  Any positivity used to divide by the centered energy is an
explicit hypothesis; no MMNN covariance or ridge lower bound is asserted.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Centered target energy is nonnegative because it is an `L²` inner square. -/
theorem centeredTargetL2Energy_nonneg (target : RealTrigPolynomial) :
    0 ≤ target.centeredTargetL2Energy :=
  real_inner_self_nonneg

/-- The weighted centered coordinate is bounded by the exact synthesis
norm-squared. -/
theorem centeredTargetL2_weightedCoordinate_le_norm_sq
    (target : RealTrigPolynomial) (a b : ℝ) :
    b ^ 2 * target.centeredTargetL2Energy ≤
      ‖target.centeredTargetL2Synthesis a b‖ ^ 2 := by
  rw [target.norm_sq_centeredTargetL2Synthesis_eq]
  nlinarith [sq_nonneg a]

/-- The constant coordinate is bounded by the exact synthesis norm-squared. -/
theorem centeredTargetL2_constantCoordinate_le_norm_sq
    (target : RealTrigPolynomial) (a b : ℝ) :
    a ^ 2 ≤ ‖target.centeredTargetL2Synthesis a b‖ ^ 2 := by
  rw [target.norm_sq_centeredTargetL2Synthesis_eq]
  have hweighted : 0 ≤ b ^ 2 * target.centeredTargetL2Energy :=
    mul_nonneg (sq_nonneg b) target.centeredTargetL2Energy_nonneg
  linarith

/-- With an explicitly positive centered energy, the unweighted centered
coefficient is recovered from the synthesis norm at the reciprocal energy
scale. -/
theorem centeredTargetL2_coordinate_sq_le_energy_inv_mul_norm_sq
    (target : RealTrigPolynomial) (a b : ℝ)
    (henergy : 0 < target.centeredTargetL2Energy) :
    b ^ 2 ≤ target.centeredTargetL2Energy⁻¹ *
      ‖target.centeredTargetL2Synthesis a b‖ ^ 2 := by
  calc
    b ^ 2 = b ^ 2 * (target.centeredTargetL2Energy⁻¹ *
        target.centeredTargetL2Energy) := by
      rw [inv_mul_cancel₀ henergy.ne', mul_one]
    _ = target.centeredTargetL2Energy⁻¹ *
        (b ^ 2 * target.centeredTargetL2Energy) := by ring
    _ ≤ target.centeredTargetL2Energy⁻¹ *
        ‖target.centeredTargetL2Synthesis a b‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (target.centeredTargetL2_weightedCoordinate_le_norm_sq a b)
        (inv_nonneg.mpr henergy.le)

end RealTrigPolynomial

end

end MMNNTrain
