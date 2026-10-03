import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentScoreFamilyComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyUnconditionalSmallBall
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseCoordinateCovariance
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent

/-!
Conditional laws for frozen hidden-Taylor score families whose source sections
are selected by the exposed outer-weight environment.

The normal outer matrix remains conditionally Gaussian after environment and
phase exposure.  This file makes a measurable environment-dependent source
section available to that existing split, and records its exact covariance
formula.  It does not construct a positive covariance margin or a small-ball
bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The frozen hidden-Taylor coefficient for a source section selected from
the exposed outer-weight environment. -/
def outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
    (n r M q : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ) (j : Fin q) (k : Fin n) : ℝ :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target (v e j) k

/-- The environment-dependent coefficient is pointwise the old frozen
coefficient evaluated at the selected section. -/
theorem outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient_eq
    (n r M q : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ) (j : Fin q) (k : Fin n) :
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q e A target v j k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target (v e j) k := by
  rfl

/-- Jointly measurable selected sections give jointly measurable frozen
coefficients.  This is the only new measurability input needed by the
existing phase/normal conditional Gaussian decomposition. -/
theorem measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (j : Fin q) (k : Fin n) :
    Measurable (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q ea.1 ea.2
        target v j k) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
  have hsection : Measurable (fun eax :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      v eax.1.1 j eax.2) := by
    exact (hv j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hintegrand : Measurable (fun eax :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M eax.1.1 eax.1.2 target
        eax.2 * v eax.1.1 j eax.2 *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M eax.1.1 eax.1.2 k
            eax.2) := by
    exact
      ((measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M htarget).mul
        hsection).mul
        (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M k)
  have hintegral : Measurable (fun ea :
      OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      ∫ x,
        outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M ea.1 ea.2 target x *
          v ea.1 j x *
            outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M ea.1 ea.2 k x
              ∂normalizedIntervalMeasure) :=
    hintegrand.stronglyMeasurable.integral_prod_right'.measurable
  exact ((measurable_pi_apply k).comp
    ((measurable_outerWeightMatrixEnvironmentOutputAmplitude n r).comp measurable_fst)).mul
    hintegral

/-- A finite family of frozen normal responses with source sections selected
from the exposed environment. -/
def outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
    (n r M q : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ) (u : Fin q → Fin r → ℝ)
    (ean : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
      (Fin n → Fin r → ℝ)) : Fin q → ℝ :=
  outerWeightMatrixNormalResponseAction n r q
    (fun j k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
      ean.1.1 ean.1.2 target v j k)
    u ean.2

/-- Joint measurability of the selected sections makes the dependent normal
response family measurable in environment, phase, and normal matrix. -/
theorem measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) :
    Measurable (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
      n r M q target v u) := by
  apply measurable_pi_lambda _
  intro j
  change Measurable (fun ean :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × (Fin n → Fin r → ℝ) ↦
      ∑ k, ∑ i,
        outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q ean.1.1
          ean.1.2 target v j k * u j i * ean.2 k i)
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
    v htarget hv j k).comp measurable_fst).mul measurable_const |>.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd))

/-- The tangential frozen response for an environment-selected family. -/
def outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricTangentialFamily
    (n r M q : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) : Fin q → ℝ :=
  outerWeightMatrixNormalResponseAction n r q
    (fun j k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
      ep.1 ep.2 target v j k)
    u ep.2

/-- The tangential selected family is measurable in the exposed environment
and phase matrix. -/
theorem
    measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricTangentialFamily
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) :
    Measurable (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricTangentialFamily
      n r M q target v u) := by
  apply measurable_pi_lambda _
  intro j
  change Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      ∑ k, ∑ i,
        outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q ep.1 ep.2
          target v j k * u j i * ep.2 k i)
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro i _
  exact (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
    v htarget hv j k).mul measurable_const |>.mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd))

/-- The full environment-selected frozen family adds its exposed tangential
response to the normal response family. -/
def outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
    (n r M q : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ) (u : Fin q → Fin r → ℝ)
    (ex : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × (Fin q → ℝ)) :
    Fin q → ℝ :=
  outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricTangentialFamily n r M q
    target v u ex.1 + ex.2

/-- The full selected frozen family is measurable. -/
theorem measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) :
    Measurable (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
      n r M q target v u) := by
  apply measurable_pi_lambda _
  intro j
  change Measurable (fun ex :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × (Fin q → ℝ) ↦
      outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricTangentialFamily n r M q
        target v u ex.1 j + ex.2 j)
  exact ((measurable_pi_apply j).comp
    ((measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricTangentialFamily
      n r M q v htarget hv u).comp measurable_fst)).add
    ((measurable_pi_apply j).comp measurable_snd)

/-- After environment and phase exposure, the selected normal family has the
conditional law obtained by mapping the established normal conditional kernel. -/
theorem initializationEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily_hasCondDistrib
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) :
    HasCondDistrib
      (fun z ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
        n r M q target v u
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
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q v htarget hv u)).snd
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  have hnormal := (
initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
    n r M)
  exact hnormal.parametric_map
    (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
      n r M q target v u)
    (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
      n r M q v htarget hv u)

/-- The literal initialized frozen candidate with environment-selected source
sections and arbitrary output covectors. -/
def initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
    (n r M q : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ) (u : Fin q → Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) : Fin q → ℝ :=
  initializationFrozenHiddenTaylorCandidateScoreFamily n r M q target
    (v (outerWeightMatrixEnvironmentTuple n r z)) u z

/-- The selected initialized candidate is the exposed tangential score plus
the selected normal response, pointwise at every raw initialization sample. -/
theorem
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors_apply_eq
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target) (hv : ∀ e j, Continuous (v e j))
    (u : Fin q → Fin r → ℝ) (z : InitializationCoordinate n r → ℝ) (j : Fin q) :
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
      n r M q target v u z j =
      outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily n r M q
        target v u
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q target v u
            ((outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst),
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).snd)) j := by
  simpa only [initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricTangentialFamily,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricTangentialFamily,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient] using
    (initializationFrozenHiddenTaylorCandidateScoreFamily_apply_eq_parametricScoreFamily
      n r M q htarget (hv (outerWeightMatrixEnvironmentTuple n r z)) u z j)

/-- The full environment-selected frozen candidate inherits the conditional
law of its selected tangential shift plus selected normal family. -/
theorem initializationEnvironmentDependentFrozenCandidate_hasCondDistrib
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) :
    HasCondDistrib
      (initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M q target v u)
      (fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q v htarget hvmeas u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
            n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
            n r M q v htarget hvmeas u)).snd
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  have hcandidate :
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M q target v u =
      (fun z ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
        n r M q target v u
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q target v u
            ((outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst),
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).snd))) := by
    funext z
    ext j
    exact
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors_apply_eq
        n r M q v htarget hvcont u z j
  rw [hcandidate]
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  exact
    (initializationEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily_hasCondDistrib
      n r M q v htarget hvmeas u).parametric_map
      (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
        n r M q target v u)
      (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
        n r M q v htarget hvmeas u)

/-- Each fiber of the selected normal family is the established normal
response kernel with the selected coefficient array. -/
theorem initializationEnvironmentDependentFrozenHiddenTaylorParametricNormalFamilyKernel_apply
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M q target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M q v htarget hv u)).snd) ep =
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q
        (fun j k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
          ep.1 ep.2 target v j k)
        u ep := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  rw [Kernel.compProd_deterministic_snd_apply]
  unfold outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
  rw [Kernel.map_apply _ (outerWeightMatrixNormalResponseAction n r q
    (fun j k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
      ep.1 ep.2 target v j k)
    u).measurable]

/-- At an exposed environment-and-phase value, the conditional kernel of the
full selected frozen-score family is its normal-response kernel translated by
the selected tangential response.  This is the kernel factorization needed by
the general covariance-eigenfamily route; it makes no diagonal-covariance
assumption. -/
theorem initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_apply
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M q target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M q v htarget hv u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M q target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M q v htarget hv u)).snd) ep =
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q
        (fun j k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
          ep.1 ep.2 target v j k)
        u ep).map
        (fun y ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricTangentialFamily
          n r M q target v u ep + y) := by
  rw [Kernel.compProd_deterministic_snd_apply]
  rw [initializationEnvironmentDependentFrozenHiddenTaylorParametricNormalFamilyKernel_apply
    n r M q v htarget hv u ep]
  rfl

/-- On a fixed exposed fiber, the selected family kernel is the existing frozen-family kernel
for the section selected by that environment. -/
theorem initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_eq_frozen
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M q target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M q v htarget hvmeas u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M q target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M q v htarget hvmeas u)).snd) ep =
      (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q target
            (v ep.1) u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M q
            htarget (hvcont ep.1) u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q target
            (v ep.1) u)
          (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M q
            htarget (hvcont ep.1) u)).snd) ep := by
  rw [initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_apply
    n r M q v htarget hvmeas u ep]
  rw [initializationFrozenHiddenTaylorParametricScoreFamilyKernel_apply
    n r M q htarget (hvcont ep.1) u ep]
  rfl

/-- Every exposed fiber of the selected full frozen-score family is jointly
Gaussian.  The translation is retained explicitly, so later covariance
certificates may use arbitrary orthonormal eigenfamilies rather than
coordinatewise independent factors. -/
theorem
    initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_hasGaussianLaw
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    HasGaussianLaw id
      ((((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q v htarget hv u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
            n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
            n r M q v htarget hv u)).snd) ep) := by
  rw [initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_apply
    n r M q v htarget hv u ep]
  let _ : IsGaussian
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q
        (fun j k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
          ep.1 ep.2 target v j k)
        u ep) := by
    simpa only [Measure.map_id] using
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
        n r M q
        (fun j k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
          ep.1 ep.2 target v j k)
        u ep).isGaussian_map
  exact IsGaussian.hasGaussianLaw_id

/-- Translation by the selected tangential family leaves the covariance of two
full frozen-score coordinates equal to the selected normal-response
covariance.  This is the concrete entry formula used by the later
finite-dimensional covariance-matrix and determinant argument. -/
theorem initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_covariance
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (i j : Fin q) :
    cov[(fun x : Fin q → ℝ ↦ x i), (fun x : Fin q → ℝ ↦ x j);
      (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q v htarget hv u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
            n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
            n r M q v htarget hv u)).snd) ep] =
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q ep.1
          ep.2 target v i k *
          outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q ep.1
            ep.2 target v j k) *
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) := by
  rw [initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_apply
    n r M q v htarget hv u ep]
  let K := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
    n r M q
    (fun a k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
      ep.1 ep.2 target v a k)
    u ep
  let c := outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricTangentialFamily
    n r M q target v u ep
  have hGaussian : HasGaussianLaw id K :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
      n r M q
      (fun a k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
        ep.1 ep.2 target v a k)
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
      (fun a k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
        ep.1 ep.2 target v a k)
      u ep i j

/-- The covariance of selected normal coordinates is the explicit product of
the selected coefficient Gram and projected-covector Gram. -/
theorem initializationEnvironmentDependentFrozenHiddenTaylorParametricNormalFamilyKernel_covariance
    (n r M q : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (htarget : Continuous target)
    (hv : ∀ j, Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin q → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (i j : Fin q) :
    cov[(fun x : Fin q → ℝ ↦ x i), (fun x : Fin q → ℝ ↦ x j);
      (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M q v htarget hv u)).snd) ep] =
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q ep.1
          ep.2 target v i k *
          outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q ep.1
            ep.2 target v j k) *
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) := by
  rw [initializationEnvironmentDependentFrozenHiddenTaylorParametricNormalFamilyKernel_apply
    n r M q v htarget hv u ep]
  exact normalResponseCoordinate_covariance
    n r M q
    (fun a k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M q
      ep.1 ep.2 target v a k)
    u ep i j

/-- A uniform covariance-factor certificate gives the five-coordinate
small-ball estimate for an environment-selected frozen candidate.  The
certificate remains an explicit analytic input; this theorem only transports
the established fiberwise Gaussian estimate through the dynamic conditional
law. -/
theorem initializationEnvironmentDependentFrozenCandidate_finFive_abs_le
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) {s t : ℝ} (hs : 0 < s)
    (hoffDiagonal : ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
      ∀ i j : Fin 5, i ≠ j →
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k *
          outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
            ep.2 target v j k) = 0 ∨
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) = 0)
    (hdiagonal : ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
      ∀ i : Fin 5,
        s ^ 2 ≤ (outerWeightVariance r : ℝ) *
          (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5
            ep.1 ep.2 target v i k ^ 2) *
          ‖outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let Y := initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
    n r M 5 target v u
  let κ :=
    ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 v htarget hvmeas u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 v htarget hvmeas u)).snd
  let B : Set (Fin 5 → ℝ) := {x | ∀ i, |x i| ≤ t}
  let c : ℝ≥0∞ := (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  let _ : IsMarkovKernel κ := by
    dsimp [κ]
    infer_instance
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      (initializationEnvironmentDependentFrozenCandidate_hasCondDistrib
        n r M 5 v htarget hvcont hvmeas u)
  let _ : IsProbabilityMeasure (μ.map X) :=
    Measure.isProbabilityMeasure_map hcond.aemeasurable_fst
  have hbox : MeasurableSet B := by
    rw [show B = ⋂ i, {x : Fin 5 → ℝ | |x i| ≤ t} by
      ext x
      simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hkernel : ∀ e, κ e B ≤ c := by
    intro e
    rw [initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_eq_frozen
      n r M 5 v htarget hvcont hvmeas u e]
    simpa only [B, c] using
      (initializationFrozenHiddenTaylorParametricScoreFamily_finFive_abs_le_of_explicit_factors
        n r M htarget (hvcont e.1) u e hs (hoffDiagonal e) (hdiagonal e))
  have hintegrated := HasCondDistrib.measure_inter_preimage_le_mul_of_forall
    hcond (A := Set.univ) (B := B) MeasurableSet.univ hbox hkernel
  have hmeasure : μ {z | ∀ i, |Y z i| ≤ t} ≤ c := by
    calc
      μ {z | ∀ i, |Y z i| ≤ t} = μ {z | X z ∈ (Set.univ : Set _) ∧ Y z ∈ B} := by
        congr with z
        simp only [B, Set.mem_ofPred_eq, Set.mem_univ, true_and]
      _ ≤ c * μ.map X Set.univ := hintegrated
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := by simp
  simpa only [μ, Y, c] using hmeasure

/-- The covariance-factor data needed for a dynamic frozen candidate, required
only on a measurable exposed-environment event.  Its complement is retained
as an explicit probability charge. -/
def HasEnvironmentDependentFrozenCandidateFiveFactorCertificateOn
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (u : Fin 5 → Fin r → ℝ)
    (s : ℝ) (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))) : Prop :=
  ∀ ep ∈ E,
    (∀ i j : Fin 5, i ≠ j →
      (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
        ep.2 target v i k *
        outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v j k) = 0 ∨
      inner ℝ
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) = 0) ∧
    (∀ i : Fin 5,
      s ^ 2 ≤ (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5
          ep.1 ep.2 target v i k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2)

/-- An eventwise dynamic factor certificate yields the frozen-candidate box
tail after charging only the complement of that exposed environment event. -/
theorem initializationEnvironmentDependentFrozenCandidate_finFive_abs_le_of_factors_on
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {s t : ℝ} (hs : 0 < s)
    (hfactor : HasEnvironmentDependentFrozenCandidateFiveFactorCertificateOn
      n r M target v u s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let Y := initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
    n r M 5 target v u
  let κ :=
    ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 v htarget hvmeas u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 v htarget hvmeas u)).snd
  let B : Set (Fin 5 → ℝ) := {x | ∀ i, |x i| ≤ t}
  let c : ℝ≥0∞ := (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  let _ : IsMarkovKernel κ := by
    dsimp [κ]
    infer_instance
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      (initializationEnvironmentDependentFrozenCandidate_hasCondDistrib
        n r M 5 v htarget hvcont hvmeas u)
  have hbox : MeasurableSet B := by
    rw [show B = ⋂ i, {x : Fin 5 → ℝ | |x i| ≤ t} by
      ext x
      simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    rw [initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_eq_frozen
      n r M 5 v htarget hvcont hvmeas u e]
    simpa only [B, c] using
      (initializationFrozenHiddenTaylorParametricScoreFamily_finFive_abs_le_of_explicit_factors
        n r M htarget (hvcont e.1) u e hs (hfactor e he).1 (hfactor e he).2)
  have hmeasure := HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    hcond hE hbox hkernel
  change μ (Y ⁻¹' B) ≤ μ.map X Eᶜ + c
  exact hmeasure

end

end MMNNTrain
