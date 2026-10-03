import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricNormalFamily
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseCoordinateCovariance
import MMNNTrain.Scaffold.Probability.Conditioning.ParametricConditionalMapKernel

/-!
Fiberwise identification and covariance transport for finite families of
phase-dependent frozen normal actions.  This is the reusable route from the
dependent conditional law to the existing finite normal-response calculus; it
does not establish a covariance margin or a small-ball estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- At every exposed environment-and-phase value, the dependent kernel of a
finite frozen normal family is the established finite normal-response kernel
with the frozen coefficient array. -/
theorem initializationFrozenHiddenTaylorParametricNormalFamilyKernel_apply
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
          n r M q htarget hv u)).snd) ep =
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q
        (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v j) k)
        u ep := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  rw [Kernel.compProd_deterministic_snd_apply]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
  rw [Kernel.map_apply _ (outerWeightMatrixNormalResponseAction n r q
    (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
      target (v j) k)
    u).measurable]

/-- Each phase-exposed fiber of the finite dependent frozen normal family is
jointly Gaussian. -/
theorem initializationFrozenHiddenTaylorParametricNormalFamilyKernel_hasGaussianLaw
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    HasGaussianLaw id
      (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
            n r M q htarget hv u)).snd ep) := by
  rw [initializationFrozenHiddenTaylorParametricNormalFamilyKernel_apply n r M q htarget hv u ep]
  exact initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
    n r M q
    (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
      target (v j) k)
    u ep

/-- The covariance of two coordinates of the dependent frozen normal family
is the explicit product of its frozen coefficient Gram and projected-test
Gram. -/
theorem initializationFrozenHiddenTaylorParametricNormalFamilyKernel_covariance
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (i j : Fin q) :
    cov[(fun x : Fin q → ℝ ↦ x i), (fun x : Fin q → ℝ ↦ x j);
      (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
            n r M q htarget hv u)).snd) ep] =
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v i) k *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
            target (v j) k) *
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) := by
  rw [initializationFrozenHiddenTaylorParametricNormalFamilyKernel_apply n r M q htarget hv u ep]
  exact normalResponseCoordinate_covariance n r M q
    (fun a k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
      target (v a) k)
    u ep i j

end

end MMNNTrain
