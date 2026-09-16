import MMNNTrain.TargetCenteredCoordinateCoercivity

/-!
An explicit deterministic norm cap for the two centered target coordinates.

This supplies the uniform target factor required by the conditional
direct-Taylor outer-row tail; it carries no initialization-probability claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The largest norm of the constant and centered-target coordinate, expressed
through the exact centered `L²` energy. -/
def centeredTargetL2BasisNormCap (target : RealTrigPolynomial) : ℝ :=
  max 1 (Real.sqrt target.centeredTargetL2Energy)

/-- Both centered target coordinates are bounded by their deterministic common
norm cap. -/
theorem norm_centeredTargetL2Basis_le_basisNormCap
    (target : RealTrigPolynomial) (i : Fin 2) :
    ‖target.centeredTargetL2Basis i‖ ≤ target.centeredTargetL2BasisNormCap := by
  fin_cases i
  · change ‖oneL2‖ ≤ target.centeredTargetL2BasisNormCap
    exact norm_oneL2_le_one.trans (le_max_left _ _)
  · have hsq : ‖target.centeredTargetL2‖ ^ 2 = target.centeredTargetL2Energy := by
      simpa only [centeredTargetL2Energy] using
        (real_inner_self_eq_norm_sq target.centeredTargetL2).symm
    calc
      ‖target.centeredTargetL2‖ = |‖target.centeredTargetL2‖| :=
        (abs_of_nonneg (norm_nonneg _)).symm
      _ = Real.sqrt (‖target.centeredTargetL2‖ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ = Real.sqrt target.centeredTargetL2Energy := by rw [hsq]
      _ ≤ target.centeredTargetL2BasisNormCap := le_max_right _ _

end RealTrigPolynomial

end

end MMNNTrain
