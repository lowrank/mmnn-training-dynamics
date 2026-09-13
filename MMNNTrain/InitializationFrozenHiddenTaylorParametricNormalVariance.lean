import MMNNTrain.InitializationFrozenHiddenTaylorParametricNormalKernel
import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseVariance

/-!
Exact scalar variance of the phase-dependent frozen normal action.  This
transports the established normal-response variance through the fiberwise
conditional-kernel identification; it asserts no positive lower bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- In an exposed environment-and-phase fiber, the scalar parameter-dependent
frozen normal action has the explicit projected-row variance. -/
theorem initializationFrozenHiddenTaylorParametricNormalKernel_variance
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Var[id;
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
            n r M htarget hv u)).snd ep] =
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target v k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm u)‖ ^ 2 := by
  rw [initializationFrozenHiddenTaylorParametricNormalKernel_apply n r M htarget hv u ep]
  rw [Kernel.map_apply _ (measurable_pi_apply 0),
    variance_map measurable_id.aemeasurable (measurable_pi_apply 0).aemeasurable]
  simp only [Function.id_comp]
  unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
  rw [Kernel.map_apply _ (outerWeightMatrixNormalResponseAction n r 1
      (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target v)
      (fun _ ↦ u)).measurable,
    variance_map (measurable_pi_apply 0).aemeasurable
      (outerWeightMatrixNormalResponseAction n r 1
        (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target v)
        (fun _ ↦ u)).measurable.aemeasurable]
  change Var[outerWeightMatrixScalarResponse n r
    (fun k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2 target v k)
    u;
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M ep] = _
  exact normalConditionalKernel_scalarResponse_variance n r M ep
    (fun k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2 target v k) u

end

end MMNNTrain
