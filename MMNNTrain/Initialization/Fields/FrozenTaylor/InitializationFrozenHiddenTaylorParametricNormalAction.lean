import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientMeasurable
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorNormalScoreIntegrable
import MMNNTrain.Scaffold.Probability.Conditioning.ParametricConditionalMap

/-!
The phase-dependent normal action of the frozen hidden-Taylor score and its
conditional kernel.  The coefficient field reads only the exposed environment
and tangential matrix; the normal matrix remains the conditionally Gaussian
input.  No covariance lower bound or small-ball estimate is claimed.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The scalar frozen normal response as a measurable map of exposed
environment/phase data and a normal outer matrix. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction (n r M : ℕ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ)
    (ean : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) : ℝ :=
  outerWeightMatrixNormalResponseAction n r 1
    (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ean.1.1 ean.1.2
      target v)
    (fun _ ↦ u) ean.2 0

/-- Under continuous target and test section, the phase-dependent frozen
normal action is measurable in its exposed data and normal matrix. -/
theorem measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) :
    Measurable (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M
      target v u) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
  change Measurable (fun ean : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ) => ∑ k, ∑ i,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ean.1.1 ean.1.2 target v k *
      u i * ean.2 k i)
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M
    htarget hv k).comp measurable_fst).mul measurable_const |>.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd))

/-- The frozen normal score is the phase-dependent normal action when its
exposed data and normal matrix are supplied explicitly. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_parametricNormalAction
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A N : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A N target v u =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M target v u
        ((e, A), N) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
  exact outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_action_apply_of_continuous
    n r M e A N htarget hv u

/-- After environment and tangential phase exposure, the frozen normal action
has the conditional law obtained by applying its measurable parameter-dependent
map to the existing normal conditional kernel. -/
theorem
    initializationFrozenHiddenTaylorParametricNormalAction_hasCondDistrib
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) :
    HasCondDistrib
      (fun z => outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M
        target v u
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd))
      (fun z =>
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
            n r M htarget hv u)).snd
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  exact
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
      n r M).parametric_map
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M target v u)
      (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
        n r M htarget hv u)

/-- The normal summand of the frozen score itself has the preceding
phase-dependent conditional law after environment and tangential phase
exposure. -/
theorem initializationOuterWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_hasCondDistrib
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) :
    HasCondDistrib
      (fun z => outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M
        (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd
        target v u)
      (fun z =>
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction
            n r M htarget hv u)).snd
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hnormal :
      (fun z => outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M
        (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd
        target v u) =
      (fun z => outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M
        target v u
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd)) := by
    funext z
    exact outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_parametricNormalAction
      n r M (outerWeightMatrixEnvironmentTuple n r z)
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).snd
      htarget hv u
  rw [hnormal]
  exact
    initializationFrozenHiddenTaylorParametricNormalAction_hasCondDistrib
      n r M htarget hv u

end

end MMNNTrain
