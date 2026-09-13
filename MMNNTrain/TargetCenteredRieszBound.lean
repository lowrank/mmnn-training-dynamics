import MMNNTrain.TargetCenteredFiniteRank

/-!
The Cauchy--Schwarz bound for the normalized centered-target Riesz
coordinate.  The only quantitative input is the explicitly assumed positive
centered energy; no covariance or ridge assertion is made.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Cauchy--Schwarz controls the normalized centered target coordinate of an
arbitrary normalized `L²` function at the reciprocal centered-energy scale. -/
theorem sq_abs_centeredTargetL2Coordinate_le_energy_inv_mul_norm_sq
    (target : RealTrigPolynomial) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (henergy : 0 < target.centeredTargetL2Energy) :
    |target.centeredTargetL2Coordinate f| ^ 2 ≤
      target.centeredTargetL2Energy⁻¹ * ‖f‖ ^ 2 := by
  have hcauchy := real_inner_mul_inner_self_le target.centeredTargetL2 f
  have hcauchy' : (inner ℝ target.centeredTargetL2 f) ^ 2 ≤
      target.centeredTargetL2Energy * ‖f‖ ^ 2 := by
    simpa only [pow_two, centeredTargetL2Energy,
      real_inner_self_eq_norm_sq] using hcauchy
  rw [centeredTargetL2Coordinate, smul_apply, innerSL_apply_apply, sq_abs]
  calc
    (target.centeredTargetL2Energy⁻¹ *
        inner ℝ target.centeredTargetL2 f) ^ 2 =
        target.centeredTargetL2Energy⁻¹ ^ 2 *
          (inner ℝ target.centeredTargetL2 f) ^ 2 := by ring
    _ ≤ target.centeredTargetL2Energy⁻¹ ^ 2 *
        (target.centeredTargetL2Energy * ‖f‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_left hcauchy' (sq_nonneg _)
    _ = target.centeredTargetL2Energy⁻¹ * ‖f‖ ^ 2 := by
      calc
        target.centeredTargetL2Energy⁻¹ ^ 2 *
            (target.centeredTargetL2Energy * ‖f‖ ^ 2) =
            target.centeredTargetL2Energy⁻¹ *
              (target.centeredTargetL2Energy⁻¹ *
                target.centeredTargetL2Energy) * ‖f‖ ^ 2 := by ring
        _ = target.centeredTargetL2Energy⁻¹ * 1 * ‖f‖ ^ 2 := by
          rw [inv_mul_cancel₀ henergy.ne']
        _ = _ := by ring

end RealTrigPolynomial

end

end MMNNTrain
