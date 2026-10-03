import MMNNTrain.Scaffold.LinearAlgebra.FiniteRankL2Energy
import MMNNTrain.Model.Operators.L2TangentFeatures

/-!
The concrete normalized finite-rank tangent operator on the source `L²`
space.  At this stage this file records only the elementary operator facts;
no covariance lower bound or energy identification is asserted.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite-rank tangent operator, normalized by the input dimension. -/
def normalizedL2TangentOperator {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (1 / (n : ℝ)) • finiteRankL2EnergyOperator normalizedIntervalMeasure
    (tangentCoordinateFeatureL2 fixed parameters)

/-- The normalized operator is the corresponding finite sum of tangent
coordinate rank-one operators. -/
theorem normalizedL2TangentOperator_apply {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    normalizedL2TangentOperator fixed parameters f =
      (1 / (n : ℝ)) • ∑ c,
        (inner ℝ (tangentCoordinateFeatureL2 fixed parameters c) f) •
          tangentCoordinateFeatureL2 fixed parameters c := by
  simp [normalizedL2TangentOperator, finiteRankL2EnergyOperator]

/-- The normalized tangent operator has nonnegative quadratic form. -/
theorem normalizedL2TangentOperator_quadratic_nonneg {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    0 ≤ inner ℝ (normalizedL2TangentOperator fixed parameters f) f := by
  simpa [normalizedL2TangentOperator, smul_apply, inner_smul_left] using
    mul_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))
      (finiteRankL2EnergyOperator_quadratic_nonneg normalizedIntervalMeasure
        (tangentCoordinateFeatureL2 fixed parameters) f)

/-- The normalized tangent operator is self-adjoint. -/
theorem normalizedL2TangentOperator_isSelfAdjoint {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    IsSelfAdjoint (normalizedL2TangentOperator fixed parameters) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  change ((1 / (n : ℝ)) • ∑ c, InnerProductSpace.rankOne ℝ
    (tangentCoordinateFeatureL2 fixed parameters c)
    (tangentCoordinateFeatureL2 fixed parameters c)).toLinearMap.IsSymmetric
  apply LinearMap.IsSymmetric.smul
  · simp
  rw [ContinuousLinearMap.toLinearMap_sum]
  apply LinearMap.isSymmetric_sum
  intro c _
  exact InnerProductSpace.isSymmetric_rankOne_self _

end

end MMNNTrain
