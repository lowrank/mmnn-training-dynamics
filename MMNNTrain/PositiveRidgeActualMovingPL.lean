import MMNNTrain.PositiveRidgeMovingCoercivity
import MMNNTrain.ActualTangentOperatorFeatureDrift
import MMNNTrain.L2TangentCoordinateEnergy

/-!
# Actual population-gradient PL from a fixed rational low filter

The low filter is fixed at the entry tangent operator.  Its small action on
the current residual and a small moving-operator drift imply the manuscript's
PL inequality for the literal four-block population gradient.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The quadratic form of the actual unnormalized tangent operator at the
literal residual is the four-block squared population-gradient norm. -/
theorem inner_populationL2TangentOperator_residualL2_eq_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : RealTrigPolynomial)
    (hn : n ≠ 0) :
    inner ℝ (populationL2TangentOperator fixed parameters
        (residualL2 fixed parameters target.continuous_eval))
        (residualL2 fixed parameters target.continuous_eval) =
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  rw [populationL2TangentOperator_eq_finiteRankL2EnergyOperator
    fixed parameters hn]
  rw [inner_finiteRankL2EnergyOperator_apply]
  exact sum_sq_inner_tangentCoordinateFeatureL2_residualL2_eq_trainableNormSq
    fixed parameters target.continuous_eval

/-- The `1/8` moving-kernel and low-residual margins give the actual
manuscript-scale PL inequality at any iterate. -/
theorem populationGradient_pl_of_positiveRidgeLowFilter_and_movingKernel
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (entry parameters : TrainableParameters n r)
    (hn : n ≠ 0) {mu : ℝ} (hmu : 0 < mu)
    (hmove : ‖populationL2TangentOperator fixed parameters -
        populationL2TangentOperator fixed entry‖ ≤ (n : ℝ) * mu / 8)
    (hlow : ‖positiveRidgeLowFilter
        (populationL2TangentOperator fixed entry)
        (populationL2TangentOperator_quadratic_nonneg fixed entry)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2 fixed parameters target.continuous_eval)‖ ≤
      ‖residualL2 fixed parameters target.continuous_eval‖ / 8) :
    (n : ℝ) * mu * populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  let e := residualL2 fixed parameters target.continuous_eval
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcoercive := positiveRidgeLowFilter_moving_coercive
    (populationL2TangentOperator fixed entry)
    (populationL2TangentOperator fixed parameters)
    (populationL2TangentOperator_isSelfAdjoint fixed entry)
    (populationL2TangentOperator_quadratic_nonneg fixed entry)
    (mul_pos hnpos hmu) hmove e hlow
  have hnorm : ‖e‖ ^ 2 = 2 * populationLoss fixed parameters target.eval := by
    rw [← real_inner_self_eq_norm_sq]
    exact residualL2_inner_self_eq_two_populationLoss
      fixed parameters target.continuous_eval
  rw [hnorm, inner_populationL2TangentOperator_residualL2_eq_trainableNormSq
    fixed parameters target hn] at hcoercive
  nlinarith

/-- The absolute low-filter threshold used in a capture argument is enough
for the relative form above whenever the current loss exceeds `eps`. -/
theorem populationGradient_pl_above_threshold_of_positiveRidgeLowFilter
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (entry parameters : TrainableParameters n r)
    (hn : n ≠ 0) {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 ≤ eps)
    (habove : eps < populationLoss fixed parameters target.eval)
    (hmove : ‖populationL2TangentOperator fixed parameters -
        populationL2TangentOperator fixed entry‖ ≤ (n : ℝ) * mu / 8)
    (hlow : ‖positiveRidgeLowFilter
        (populationL2TangentOperator fixed entry)
        (populationL2TangentOperator_quadratic_nonneg fixed entry)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2 fixed parameters target.continuous_eval)‖ ≤
      Real.sqrt eps / 8) :
    (n : ℝ) * mu * populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  let e := residualL2 fixed parameters target.continuous_eval
  have hnorm : ‖e‖ ^ 2 = 2 * populationLoss fixed parameters target.eval := by
    rw [← real_inner_self_eq_norm_sq]
    exact residualL2_inner_self_eq_two_populationLoss
      fixed parameters target.continuous_eval
  have hsqrt : Real.sqrt eps ≤ ‖e‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [Real.sq_sqrt heps, hnorm]
    linarith
  apply populationGradient_pl_of_positiveRidgeLowFilter_and_movingKernel
    fixed target entry parameters hn hmu hmove
  exact hlow.trans (div_le_div_of_nonneg_right hsqrt (by norm_num))

#print axioms inner_populationL2TangentOperator_residualL2_eq_trainableNormSq
#print axioms populationGradient_pl_of_positiveRidgeLowFilter_and_movingKernel
#print axioms populationGradient_pl_above_threshold_of_positiveRidgeLowFilter

end

end MMNNTrain
