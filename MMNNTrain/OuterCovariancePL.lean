import MMNNTrain.OuterEmpiricalCovariance
import MMNNTrain.L2TangentAnalysis
import MMNNTrain.NormalizedL2TangentEnergyBridge

/-!
The deterministic bridge from the output-amplitude covariance to the
population-gradient PL field.  The output block is a literal subfamily of
the full tangent feature, so any lower bound for its normalized covariance
quadratic form is already a lower bound for the full normalized tangent
energy.  This file makes no such quantitative lower-bound assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The normalized output-feature covariance quadratic form is bounded by
the normalized full tangent-operator quadratic form. -/
theorem normalizedOutputFeatureCovariance_quadratic_le_normalizedL2TangentOperator
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) f ≤
      inner ℝ (normalizedL2TangentOperator fixed parameters f) f := by
  rw [inner_normalizedOutputFeatureCovariance_apply,
    inner_normalizedL2TangentOperator_apply_eq_l2TangentAnalysis_sum_sq,
    sum_tangentCoordinate_expand]
  apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  simp only [l2TangentAnalysis]
  have houtputBias :
      0 ≤ (inner ℝ
        (tangentCoordinateFeatureL2 fixed parameters .outputBias) f) ^ 2 :=
    sq_nonneg _
  have hhiddenBias :
      0 ≤ ∑ i, (inner ℝ
        (tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)) f) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhiddenWeight :
      0 ≤ ∑ i, ∑ j, (inner ℝ
        (tangentCoordinateFeatureL2 fixed parameters (.hiddenWeight i j)) f) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- An output-feature covariance lower bound for the actual residual gives
the concrete population-gradient PL inequality needed by the trajectory
certificate.  The analytic shell/parametrix argument remains responsible
for providing `hlower`. -/
theorem populationGradient_pl_of_normalizedOutputFeatureCovariance_energy_lower
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (mu : ℝ) (hn : n ≠ 0)
    (hlower : mu * populationLoss fixed parameters target ≤
      inner ℝ
        (normalizedOutputFeatureCovariance fixed parameters
          (residualL2 fixed parameters htarget))
        (residualL2 fixed parameters htarget)) :
    (n : ℝ) * mu * populationLoss fixed parameters target ≤
      trainableNormSq (populationGradient fixed parameters target) := by
  apply populationGradient_pl_of_normalizedL2TangentOperator_energy_lower
    fixed parameters htarget mu hn
  exact hlower.trans
    (normalizedOutputFeatureCovariance_quadratic_le_normalizedL2TangentOperator
      fixed parameters (residualL2 fixed parameters htarget))

end

end MMNNTrain
