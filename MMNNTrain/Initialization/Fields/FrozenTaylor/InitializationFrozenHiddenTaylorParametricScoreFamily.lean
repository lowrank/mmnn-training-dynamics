import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCompressedScore
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricNormalFamily

/-!
Finite families of full frozen hidden-Taylor candidate scores after phase
exposure.  A measurable tangential shift is added to the already conditioned
normal family.  This is an exact frozen-candidate conditional-law interface;
it does not compare with the nonlinear score or assert a covariance margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The finite tangential response read entirely from the exposed environment
and phase matrix. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily
    (n r M q : ℕ) (target : ℝ → ℝ) (v : Fin q → ℝ → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) : Fin q → ℝ :=
  outerWeightMatrixNormalResponseAction n r q
    (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
      target (v j) k)
    u ep.2

/-- A tangential-family coordinate is the corresponding scalar tangential
frozen score. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily_apply
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ} (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (j : Fin q) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily n r M q target v u
      ep j =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore n r M ep.1 ep.2 ep.2
        target (v j) (u j) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily
  rw [outerWeightMatrixNormalResponseAction_apply]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_action_apply_of_continuous
    n r M ep.1 ep.2 ep.2 htarget (hv j) (u j),
    outerWeightMatrixNormalResponseAction_apply]

/-- The exposed tangential response family is measurable for continuous target
and source test sections. -/
theorem measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ} (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (u : Fin q → Fin r → ℝ) :
    Measurable (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily
      n r M q target v u) := by
  apply measurable_pi_lambda _
  intro j
  change Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
    ∑ k, ∑ i,
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2 target
        (v j) k * u j i * ep.2 k i)
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro i _
  exact (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M htarget
    (hv j) k).mul measurable_const |>.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd))

/-- The full phase-parameter-dependent frozen candidate family adds its
exposed tangential response to an already sampled normal response family. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
    (n r M q : ℕ) (target : ℝ → ℝ) (v : Fin q → ℝ → ℝ) (u : Fin q → Fin r → ℝ)
    (ex : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × (Fin q → ℝ)) :
    Fin q → ℝ :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily n r M q target v u
    ex.1 + ex.2

/-- The full phase-parameter-dependent frozen candidate family is measurable. -/
theorem measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ} (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (u : Fin q → Fin r → ℝ) :
    Measurable (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
      n r M q target v u) := by
  apply measurable_pi_lambda _
  intro j
  change Measurable (fun ex :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × (Fin q → ℝ) ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily n r M q target v u
      ex.1 j + ex.2 j)
  exact ((measurable_pi_apply j).comp
    ((measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily
      n r M q htarget hv u).comp measurable_fst)).add
    ((measurable_pi_apply j).comp measurable_snd)

/-- After environment-and-phase exposure, the full frozen candidate family has
the conditional law obtained by adding the measurable tangential shift to the
established dependent normal-family kernel. -/
theorem initializationFrozenHiddenTaylorParametricScoreFamily_hasCondDistrib
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ} (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (u : Fin q → Fin r → ℝ) :
    HasCondDistrib
      (fun z ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q
        target v u
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u
            ((outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst),
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).snd)))
      (fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q
            target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
            n r M q htarget hv u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q
            target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
            n r M q htarget hv u)).snd
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  exact
    (initializationFrozenHiddenTaylorParametricNormalFamily_hasCondDistrib n r M q
      htarget hv u).parametric_map
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q target v u)
      (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
        n r M q htarget hv u)

/-- The generic finite family of full frozen hidden-Taylor candidate scores at
an initialization sample. -/
def initializationFrozenHiddenTaylorCandidateScoreFamily
    (n r M q : ℕ) (target : ℝ → ℝ) (v : Fin q → ℝ → ℝ) (u : Fin q → Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) : Fin q → ℝ :=
  fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M
    (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
    target (v j) (u j)

/-- Each initialization-sample frozen candidate coordinate equals its exposed
tangential shift plus its phase-dependent normal response coordinate. -/
theorem initializationFrozenHiddenTaylorCandidateScoreFamily_apply_eq_parametricScoreFamily
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ} (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (u : Fin q → Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) (j : Fin q) :
    initializationFrozenHiddenTaylorCandidateScoreFamily n r M q target v u z j =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q target v u
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u
            ((outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst),
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).snd)) j := by
  have hfst :
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst =
        fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r z)).mulVec
          (initializationOuterWeightMatrix n r z l) := by
    rfl
  have hsnd :
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).snd =
        fun l ↦ (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r z)).mulVec
          (initializationOuterWeightMatrix n r z l) := by
    rfl
  unfold initializationFrozenHiddenTaylorCandidateScoreFamily
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorScore_eq_projected_add_normal_action
    n r M (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
    htarget (hv j) (u j)]
  rw [← hfst, ← hsnd]
  simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily, Pi.add_apply]
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily_apply
    n r M q htarget hv u
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
    j]
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily_apply]
  rfl

/-- The generic finite frozen candidate family therefore has the conditional
law of the exposed tangential shift plus the dependent normal response family. -/
theorem initializationFrozenHiddenTaylorCandidateScoreFamily_hasCondDistrib
    (n r M q : ℕ) {target : ℝ → ℝ} {v : Fin q → ℝ → ℝ} (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (u : Fin q → Fin r → ℝ) :
    HasCondDistrib
      (initializationFrozenHiddenTaylorCandidateScoreFamily n r M q target v u)
      (fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q
            target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
            n r M q htarget hv u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q
            target v u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
            n r M q htarget hv u)).snd
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  have hcandidate :
      (initializationFrozenHiddenTaylorCandidateScoreFamily n r M q target v u) =
      (fun z ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q
        target v u
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target v u
            ((outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst),
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).snd))) := by
    funext z
    ext j
    exact initializationFrozenHiddenTaylorCandidateScoreFamily_apply_eq_parametricScoreFamily
      n r M q htarget hv u z j
  rw [hcandidate]
  exact initializationFrozenHiddenTaylorParametricScoreFamily_hasCondDistrib n r M q htarget hv u

end

end MMNNTrain
