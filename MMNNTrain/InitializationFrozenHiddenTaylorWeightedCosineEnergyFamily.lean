import MMNNTrain.InitializationFrozenHiddenTaylorWeightedCosineEnergy

/-!
The coefficient Gram of a finite family of compressed frozen sections.

This is the deterministic off-diagonal extension of the weighted cosine
energy identity.  It puts every finite point/chord mesh into the same positive
finite-rank `L²` Gram form, but does not supply a uniform lower bound for that
Gram.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The bilinear weighted cosine energy of two frozen residual sections is
exactly the inner product of their amplitude-dependent coefficient rows.  A
future compressed point/chord finite net can use these entries as its
coefficient Gram matrix. -/
theorem inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator_apply_cross
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v w : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) (hw : Continuous w) :
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator n r M e A
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target v
          htarget hv))
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target w
        htarget hw) =
      ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target w k := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator
  unfold finiteRankL2EnergyOperator
  rw [sum_apply, sum_inner]
  apply Finset.sum_congr rfl
  intro k _
  rw [InnerProductSpace.inner_left_rankOne_apply, real_inner_comm]
  rw [inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2_eq_coefficient
    n r M e A target v htarget hv k,
    inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2_eq_coefficient
      n r M e A target w htarget hw k]

end

end MMNNTrain
