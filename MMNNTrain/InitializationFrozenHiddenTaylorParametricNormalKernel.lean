import MMNNTrain.InitializationFrozenHiddenTaylorParametricNormalAction

/-!
Fiberwise identification of the parameter-dependent frozen normal action with
the established singleton normal-response kernel.  This is a conditional-law
transport only; it makes no covariance or score lower-bound assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- In each exposed environment-and-phase fiber, the scalar dependent action
kernel is the singleton normal-response kernel followed by evaluation at its
only coordinate. -/
theorem initializationFrozenHiddenTaylorParametricNormalKernel_apply
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
          n r M htarget hv u)).snd) ep =
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M 1
        (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target v)
        (fun _ ↦ u)).map (fun y : Fin 1 → ℝ ↦ y 0)) ep := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  ext s hs
  rw [Kernel.snd_apply' _ ep hs,
    Kernel.compProd_deterministic_apply
      (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
        n r M htarget hv u)
      (measurable_snd hs)]
  unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
  rw [Kernel.map_apply _ (measurable_pi_apply 0),
    Kernel.map_apply _ (outerWeightMatrixNormalResponseAction n r 1
      (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target v)
      (fun _ ↦ u)).measurable,
    Measure.map_apply (measurable_pi_apply 0) hs,
    Measure.map_apply (outerWeightMatrixNormalResponseAction n r 1
      (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target v)
      (fun _ ↦ u)).measurable ((measurable_pi_apply 0) hs)]
  congr 1

/-- Each fixed fiber of the scalar parameter-dependent frozen normal action
is Gaussian, by its exact singleton normal-response representation. -/
theorem initializationFrozenHiddenTaylorParametricNormalKernel_hasGaussianLaw
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    HasGaussianLaw id
      (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
            n r M htarget hv u)).snd ep) := by
  rw [initializationFrozenHiddenTaylorParametricNormalKernel_apply n r M htarget hv u ep]
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  rw [Kernel.map_apply _ (measurable_pi_apply 0)]
  change HasGaussianLaw id
    ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel n r M 1
      (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2 target v)
      (fun _ ↦ u) ep).map L)
  have hGaussian :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
      n r M 1
      (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2 target v)
      (fun _ ↦ u) ep
  let _ : IsGaussian
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel n r M 1
        (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target v)
        (fun _ ↦ u) ep) := by
    simpa only [Measure.map_id] using hGaussian.isGaussian_map
  exact (isGaussian_map_of_measurable L.measurable).hasGaussianLaw_id

end

end MMNNTrain
