import MMNNTrain.Model.Operators.NormalizedL2TangentOperator

/-!
The finite analysis coordinates of the concrete MMNN tangent features and
their exact relation to the normalized finite-rank tangent energy.  No lower
bound on that energy is asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite vector of `L²` correlations with the concrete tangent
coordinate features. -/
def l2TangentAnalysis {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) : TangentCoordinate n r → ℝ :=
  fun c => inner ℝ (tangentCoordinateFeatureL2 fixed parameters c) f

/-- The quadratic energy of the normalized tangent operator is the width
inverse times the sum of squares of its finite analysis coordinates. -/
theorem inner_normalizedL2TangentOperator_apply_eq_l2TangentAnalysis_sum_sq
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (normalizedL2TangentOperator fixed parameters f) f =
      (n : ℝ)⁻¹ * ∑ c, (l2TangentAnalysis fixed parameters f c) ^ 2 := by
  rw [normalizedL2TangentOperator, smul_apply, inner_smul_left,
    inner_finiteRankL2EnergyOperator_apply]
  simp only [l2TangentAnalysis, one_div, starRingEnd_apply, star_trivial]

end

end MMNNTrain
