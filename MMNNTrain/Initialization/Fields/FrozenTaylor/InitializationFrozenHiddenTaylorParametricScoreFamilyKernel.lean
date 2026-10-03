import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricScoreFamily
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricNormalFamilyKernel

/-!
Fiberwise identification of finite exposed frozen-score families with
translations of the established normal-response kernels.  This transports
Gaussianity and exact covariance without asserting a covariance margin or a
small-ball estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- At an exposed environment-and-phase value, the conditional kernel of the
full frozen-score family is the static normal-response kernel translated by
its deterministic tangential score family. -/
theorem initializationFrozenHiddenTaylorParametricScoreFamilyKernel_apply
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
          n r M q htarget hv u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
          n r M q htarget hv u)).snd) ep =
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q
        (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v j) k)
        u ep).map
        (fun y ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily
          n r M q target v u ep + y) := by
  rw [Kernel.compProd_deterministic_snd_apply]
  rw [initializationFrozenHiddenTaylorParametricNormalFamilyKernel_apply n r M q htarget hv u ep]
  rfl

/-- Every exposed fiber of the full frozen-score family is jointly Gaussian. -/
theorem initializationFrozenHiddenTaylorParametricScoreFamilyKernel_hasGaussianLaw
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    HasGaussianLaw id
      ((((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
            n r M q htarget hv u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
            n r M q htarget hv u)).snd) ep) := by
  rw [initializationFrozenHiddenTaylorParametricScoreFamilyKernel_apply n r M q htarget hv u ep]
  let _ : IsGaussian
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q
        (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v j) k)
        u ep) := by
    simpa only [Measure.map_id] using
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
        n r M q
        (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v j) k)
        u ep).isGaussian_map
  exact IsGaussian.hasGaussianLaw_id

/-- Translation by the exposed tangential family leaves the covariance of two
frozen-score coordinates equal to the explicit normal-response covariance. -/
theorem initializationFrozenHiddenTaylorParametricScoreFamilyKernel_covariance
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (i j : Fin q) :
    cov[(fun x : Fin q → ℝ ↦ x i), (fun x : Fin q → ℝ ↦ x j);
      (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
            n r M q htarget hv u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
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
  rw [initializationFrozenHiddenTaylorParametricScoreFamilyKernel_apply n r M q htarget hv u ep]
  let K := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
    n r M q
    (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
      target (v j) k)
    u ep
  let c := outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily
    n r M q target v u ep
  have hGaussian : HasGaussianLaw id K :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
      n r M q
      (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target (v j) k)
      u ep
  let _ : IsProbabilityMeasure K := hGaussian.isProbabilityMeasure
  have hXi : Integrable (fun x ↦ x i) K := (hGaussian.eval i).integrable
  have hXj : Integrable (fun x ↦ x j) K := (hGaussian.eval j).integrable
  have htranslation : Measurable (fun y : Fin q → ℝ ↦ c + y) :=
    measurable_const.add measurable_id
  calc
    cov[(fun x ↦ x i), (fun x ↦ x j); K.map (fun y ↦ c + y)] =
        cov[(fun y ↦ (c + y) i), (fun y ↦ (c + y) j); K] :=
      covariance_map (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable htranslation.aemeasurable
    _ = cov[(fun x ↦ x i), (fun x ↦ x j); K] := by
      simp only [Pi.add_apply]
      rw [covariance_const_add_left hXi (c i), covariance_const_add_right hXj (c j)]
    _ = _ := normalResponseCoordinate_covariance n r M q
      (fun a k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target (v a) k)
      u ep i j

/-- Translation by the exposed tangential family leaves each frozen-score
coordinate variance equal to its diagonal normal-response covariance. -/
theorem initializationFrozenHiddenTaylorParametricScoreFamilyKernel_variance
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (i : Fin q) :
    Var[(fun x : Fin q → ℝ ↦ x i);
      (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
            n r M q htarget hv u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
            n r M q htarget hv u)).snd) ep] =
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v i) k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2 := by
  rw [initializationFrozenHiddenTaylorParametricScoreFamilyKernel_apply n r M q htarget hv u ep]
  let K := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
    n r M q
    (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
      target (v j) k)
    u ep
  let c := outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily
    n r M q target v u ep
  have hGaussian : HasGaussianLaw id K :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
      n r M q
      (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target (v j) k)
      u ep
  let _ : IsProbabilityMeasure K := hGaussian.isProbabilityMeasure
  have htranslation : Measurable (fun y : Fin q → ℝ ↦ c + y) :=
    measurable_const.add measurable_id
  calc
    Var[(fun x ↦ x i); K.map (fun y ↦ c + y)] = Var[(fun y ↦ (c + y) i); K] :=
      variance_map (measurable_pi_apply i).aemeasurable htranslation.aemeasurable
    _ = Var[(fun x ↦ x i); K] := by
      simp only [Pi.add_apply]
      rw [variance_const_add (measurable_pi_apply i).aestronglyMeasurable]
    _ = _ := by
      rw [← covariance_self (measurable_pi_apply i).aemeasurable,
        normalResponseCoordinate_covariance, real_inner_self_eq_norm_sq]
      simp only [pow_two]

end

end MMNNTrain
