import MMNNTrain.Model.Operators.L2TangentCoordinateEnergy
import MMNNTrain.Model.Operators.NormalizedL2TangentOperator
import MMNNTrain.Model.Operators.NormalizedTangentEnergy

/-!
The exact identification between the concrete normalized finite-rank `L²`
tangent operator and the MMNN population-gradient energy.  This is the
operator-level landing point for the manuscript's low-spectral residual
estimate; no lower spectral estimate is asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The quadratic form of the actual normalized `L²` tangent operator at
the MMNN residual is exactly the normalized tangent energy. -/
theorem inner_normalizedL2TangentOperator_residualL2_eq_normalizedTangentKernelEnergy
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    inner ℝ
      (normalizedL2TangentOperator fixed parameters
        (residualL2 fixed parameters htarget))
      (residualL2 fixed parameters htarget) =
      normalizedTangentKernelEnergy fixed parameters target := by
  rw [normalizedL2TangentOperator, smul_apply, inner_smul_left,
    inner_finiteRankL2EnergyOperator_apply,
    sum_sq_inner_tangentCoordinateFeatureL2_residualL2_eq_trainableNormSq
      fixed parameters htarget]
  exact (normalizedTangentKernelEnergy_eq_width_inv_mul_trainableNormSq
    fixed parameters htarget).symm

/-- A lower bound for the concrete normalized `L²` tangent-operator energy
is the precise normalized PL inequality for the population gradient.  The
shell/parametrix argument must still provide this lower bound. -/
theorem populationGradient_pl_of_normalizedL2TangentOperator_energy_lower
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (mu : ℝ) (hn : n ≠ 0)
    (hlower : mu * populationLoss fixed parameters target ≤
      inner ℝ
        (normalizedL2TangentOperator fixed parameters
          (residualL2 fixed parameters htarget))
        (residualL2 fixed parameters htarget)) :
    (n : ℝ) * mu * populationLoss fixed parameters target ≤
      trainableNormSq (populationGradient fixed parameters target) := by
  have hwidth : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hscaled := mul_le_mul_of_nonneg_left hlower hwidth
  rw [inner_normalizedL2TangentOperator_residualL2_eq_normalizedTangentKernelEnergy
    fixed parameters htarget,
    ← trainableNormSq_populationGradient_eq_width_mul_normalizedTangentKernelEnergy
      fixed parameters htarget hn] at hscaled
  nlinarith

end

end MMNNTrain
