import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricNormalAction

/-!
Finite families of phase-dependent frozen normal actions.  The coefficient
of each coordinate reads only the exposed environment and tangential matrix;
the normal matrix is the conditional Gaussian input.  This is a conditional
law interface and makes no covariance-margin or small-ball assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A finite family of frozen normal responses, with one source test section
and one output covector for each coordinate. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
    (n r M q : ℕ) (target : ℝ → ℝ) (v : Fin q → ℝ → ℝ) (u : Fin q → Fin r → ℝ)
    (ean : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) : Fin q → ℝ :=
  outerWeightMatrixNormalResponseAction n r q
    (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ean.1.1 ean.1.2
      target (v j) k)
    u ean.2

/-- Each coordinate of the finite family is the previously defined scalar
parameter-dependent frozen normal action. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily_apply
    (n r M q : ℕ) (target : ℝ → ℝ) (v : Fin q → ℝ → ℝ) (u : Fin q → Fin r → ℝ)
    (ean : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) (j : Fin q) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u ean j =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M target (v j)
        (u j) ean := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
  rw [outerWeightMatrixNormalResponseAction_apply]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
  rw [outerWeightMatrixNormalResponseAction_apply]

/-- Under coordinatewise continuity of the source test sections, the finite
frozen normal action is measurable in the exposed data and normal matrix. -/
theorem measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ} (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (u : Fin q → Fin r → ℝ) :
    Measurable (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q
      target v u) := by
  apply measurable_pi_lambda _
  intro j
  change Measurable (fun ean : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ) ↦ ∑ k, ∑ i,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ean.1.1 ean.1.2 target
      (v j) k * u j i * ean.2 k i)
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M htarget
    (hv j) k).comp measurable_fst).mul measurable_const |>.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd))

/-- After exposing the environment and tangential phase, the finite family
of frozen normal responses has the conditional law given by its measurable
parameter-dependent map of the established normal conditional kernel. -/
theorem initializationFrozenHiddenTaylorParametricNormalFamily_hasCondDistrib
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ} (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (u : Fin q → Fin r → ℝ) :
    HasCondDistrib
      (fun z ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q
        target v u
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd))
      (fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q
            target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
            n r M q htarget hv u)).snd
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  exact
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
      n r M).parametric_map
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u)
      (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q
        htarget hv u)

end

end MMNNTrain
