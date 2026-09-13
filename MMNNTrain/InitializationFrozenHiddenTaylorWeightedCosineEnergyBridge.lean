import MMNNTrain.InitializationFrozenHiddenTaylorWeightedCosineEnergy
import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseVariance

/-!
The exact bridge from weighted frozen cosine energy to the phase-exposed
normal surrogate.

The frozen row coefficient already contains the initialized output amplitude.
Thus its squared Euclidean energy is the finite-rank `L²` energy of the
amplitude-weighted cosine rows.  In an exposed fiber, this energy is precisely
the coefficient factor in the normal Gaussian surrogate variance.  No lower
bound on either factor is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The conditional variance of one amplitude-dependent compressed frozen
normal response is its weighted cosine `L²` energy times the normal-covector
factor.  This is an exact identity, before any spectral or entry-shell lower
bound. -/
theorem normalConditionalKernel_frozenHiddenTaylorNormalResponse_variance_eq_weightedCosineEnergy
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Var[(fun N ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse n r M ep.1 ep.2 N
      target v u);
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M ep] =
      (outerWeightVariance r : ℝ) *
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator n r M
            ep.1 ep.2
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M ep.1 ep.2
              target v htarget hv))
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M ep.1 ep.2
            target v htarget hv) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm u)‖ ^ 2 := by
  have hresponse :
      (fun N ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse n r M ep.1 ep.2 N
        target v u) =
      outerWeightMatrixScalarResponse n r
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2 target v) u := by
    funext N
    unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse
      outerWeightMatrixScalarResponse
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hresponse, normalConditionalKernel_scalarResponse_variance]
  rw [← inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator_apply
    n r M ep.1 ep.2 target v htarget hv]

end

end MMNNTrain
