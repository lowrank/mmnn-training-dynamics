import MMNNTrain.Model.Target.TargetCenteredEnergyCoefficient

/-!
The exact normalized coordinate functional for the centered target direction.
It is finite-dimensional target-space algebra and makes no statement about
the MMNN covariance, its population analogue, or a ridge estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The normalized inner-product coordinate associated with the centered
target direction. -/
def centeredTargetL2Coordinate (target : RealTrigPolynomial) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] ℝ :=
  target.centeredTargetL2Energy⁻¹ • innerSL ℝ target.centeredTargetL2

/-- The centered-coordinate functional annihilates the constant target
direction exactly. -/
theorem centeredTargetL2Coordinate_oneL2 (target : RealTrigPolynomial) :
    target.centeredTargetL2Coordinate oneL2 = 0 := by
  rw [centeredTargetL2Coordinate, smul_apply,
    innerSL_apply_apply, target.inner_centeredTargetL2_oneL2_eq_zero]
  exact mul_zero _

/-- With nonzero centered energy, the coordinate functional normalizes the
centered target direction to one. -/
theorem centeredTargetL2Coordinate_centeredTargetL2
    (target : RealTrigPolynomial) (henergy : target.centeredTargetL2Energy ≠ 0) :
    target.centeredTargetL2Coordinate target.centeredTargetL2 = 1 := by
  rw [centeredTargetL2Coordinate, smul_apply,
    innerSL_apply_apply]
  change target.centeredTargetL2Energy⁻¹ * target.centeredTargetL2Energy = 1
  exact inv_mul_cancel₀ henergy

/-- The positive-frequency coefficient criterion gives an explicit nonzero
centered direction in the concrete normalized `L²` target space. -/
theorem centeredTargetL2_ne_zero_of_exists_nonzero_positiveCoefficient
    (target : RealTrigPolynomial)
    (hcoeff : ∃ k : Fin target.degree,
      target.cosine k.succ ≠ 0 ∨ target.sine k ≠ 0) :
    target.centeredTargetL2 ≠ 0 := by
  intro hzero
  have hcoordinate := target.centeredTargetL2Coordinate_centeredTargetL2
    (target.centeredTargetL2Energy_ne_zero_of_exists_nonzero_positiveCoefficient hcoeff)
  rw [hzero, map_zero] at hcoordinate
  norm_num at hcoordinate

end RealTrigPolynomial

end

end MMNNTrain
