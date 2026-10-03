import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10SpectralCutoff
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeProjectedGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
Conditional Gaussian law for the measurable direct-Taylor `H^10` strict split.

The direct-Taylor smooth-core cutoff now supplies measurable orthogonal high
and complement matrices.  This file turns their standardized-amplitude images
into a conditional Gaussian pair over the non-amplitude environment.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The direct-Taylor `H^10` strict-high and complementary Euclidean images
of a standardized output-amplitude vector. -/
noncomputable def sourceDirectTaylorH10StrictProjectedAmplitudePair {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n × InitialAmplitudeEuclideanSpace n :=
  fun xi ↦
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau) xi,
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceDirectTaylorH10StrictHighComplementMatrix e M tau) xi)

/-- The pair uses exactly the linear matrix actions occurring in the
deterministic direct-Taylor `H^10` threshold estimates. -/
theorem sourceDirectTaylorH10StrictProjectedAmplitudePair_eq_toEuclideanLin
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau xi =
      ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin xi,
        (sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi) :=
  rfl

/-- The direct-Taylor `H^10` projected pair is jointly measurable in the
frozen environment and standardized Euclidean amplitude. -/
theorem measurable_sourceDirectTaylorH10StrictProjectedAmplitudePair
    (n r M : ℕ) (tau : ℝ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceDirectTaylorH10StrictProjectedAmplitudePair ex.1 M tau ex.2) := by
  have hhigh : Measurable (fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceDirectTaylorH10StrictHighProjectionMatrix ex.1 M tau) ex.2) :=
    by
      let g : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) := fun p ↦
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) p.1 p.2
      have hg : Continuous g := by
        dsimp [g]
        exact Matrix.continuous_uncurry_toEuclideanCLM
      have hinput : Measurable (fun ex : NonAmplitudeEnvironment n r ×
          InitialAmplitudeEuclideanSpace n ↦
          (sourceDirectTaylorH10StrictHighProjectionMatrix ex.1 M tau, ex.2)) :=
        ((measurable_sourceDirectTaylorH10StrictHighProjectionMatrix M tau).comp measurable_fst).prodMk measurable_snd
      change Measurable (g ∘ fun ex : NonAmplitudeEnvironment n r ×
        InitialAmplitudeEuclideanSpace n ↦
        (sourceDirectTaylorH10StrictHighProjectionMatrix ex.1 M tau, ex.2))
      exact hg.measurable.comp hinput
  have hcomplement : Measurable (fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceDirectTaylorH10StrictHighComplementMatrix ex.1 M tau) ex.2) :=
    by
      let g : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) := fun p ↦
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) p.1 p.2
      have hg : Continuous g := by
        dsimp [g]
        exact Matrix.continuous_uncurry_toEuclideanCLM
      have hinput : Measurable (fun ex : NonAmplitudeEnvironment n r ×
          InitialAmplitudeEuclideanSpace n ↦
          (sourceDirectTaylorH10StrictHighComplementMatrix ex.1 M tau, ex.2)) :=
        ((measurable_sourceDirectTaylorH10StrictHighComplementMatrix M tau).comp measurable_fst).prodMk measurable_snd
      change Measurable (g ∘ fun ex : NonAmplitudeEnvironment n r ×
        InitialAmplitudeEuclideanSpace n ↦
        (sourceDirectTaylorH10StrictHighComplementMatrix ex.1 M tau, ex.2))
      exact hg.measurable.comp hinput
  exact hhigh.prodMk hcomplement

/-- At each fixed non-amplitude environment, the direct-Taylor `H^10` split
pair is a jointly Gaussian image of the standardized amplitude. -/
theorem initialization_sourceDirectTaylorH10StrictProjectedAmplitudePair_hasGaussianLaw
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    HasGaussianLaw
      (fun z ↦ sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau)).prod
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceDirectTaylorH10StrictHighComplementMatrix e M tau)))

/-- The two fixed direct-Taylor `H^10` split components have zero scalar
cross-covariance under the isotropic standardized amplitude law. -/
theorem covariance_initialization_sourceDirectTaylorH10StrictProjectedAmplitudePair_inner
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (u v : InitialAmplitudeEuclideanSpace n) :
    cov[fun z ↦ inner ℝ u
        ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z ↦ inner ℝ v
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] = 0 := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hhigh_inner (x y : InitialAmplitudeEuclideanSpace n) :
      inner ℝ x ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin y) =
        inner ℝ ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x) y := by
    rw [sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq]
    exact (Submodule.inner_starProjection_left_eq_right K x y).symm
  have hcomplement_inner (x y : InitialAmplitudeEuclideanSpace n) :
      inner ℝ x ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin y) =
        inner ℝ ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x) y := by
    rw [sourceDirectTaylorH10StrictHighComplementMatrix, map_sub, Matrix.toLpLin_one]
    change inner ℝ x (y -
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin y) =
        inner ℝ (x -
          (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x) y
    rw [inner_sub_right, inner_sub_left, hhigh_inner]
  calc
    cov[fun z ↦ inner ℝ u
        ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z ↦ inner ℝ v
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
        cov[fun z ↦ inner ℝ ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin u)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z),
          fun z ↦ inner ℝ ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin v)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z);
          initializationProbabilitySpace n r] := by
      rw [show (fun z ↦ inner ℝ u
          ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) =
          fun z ↦ inner ℝ ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin u)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) by
          funext z
          exact hhigh_inner u (initializationStandardizedOutputAmplitudeEuclideanVector n r z),
        show (fun z ↦ inner ℝ v
          ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) =
          fun z ↦ inner ℝ ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin v)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) by
          funext z
          exact hcomplement_inner v
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)]
    _ = (1 / 3 : ℝ) * inner ℝ
        ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin u)
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin v) := by
      simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
        covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp (r := r) hn
        (ContinuousLinearMap.id ℝ (InitialAmplitudeEuclideanSpace n))
        ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin u)
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin v)
    _ = 0 := by
      rw [inner_sourceDirectTaylorH10StrictHighProjection_complement_apply_eq_zero]
      ring

/-- At a fixed environment, the direct-Taylor `H^10` strict-high and
complementary Gaussian images are independent. -/
theorem initialization_sourceDirectTaylorH10StrictProjectedAmplitudePair_indepFun
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    IndepFun
      (fun z ↦ (sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst)
      (fun z ↦ (sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).snd)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  refine (initialization_sourceDirectTaylorH10StrictProjectedAmplitudePair_hasGaussianLaw
    e M tau).indepFun_of_covariance_inner ?_
  intro u v
  change cov[fun z ↦ inner ℝ u
      ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
    fun z ↦ inner ℝ v
      ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] = 0
  exact covariance_initialization_sourceDirectTaylorH10StrictProjectedAmplitudePair_inner
    hn e M tau u v

/-- The explicit conditional kernel for the direct-Taylor `H^10` strict
projected amplitude pair. -/
noncomputable def initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
    (n r M : ℕ) (tau : ℝ) :
    Kernel (NonAmplitudeEnvironment n r)
      (InitialAmplitudeEuclideanSpace n × InitialAmplitudeEuclideanSpace n) :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))).map
    (fun ex ↦ sourceDirectTaylorH10StrictProjectedAmplitudePair ex.1 M tau ex.2))

private theorem measurable_initializationStandardizedOutputAmplitudeEuclideanVector_h10
    (n r : ℕ) :
    Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
    hstandardized

/-- The direct-Taylor `H^10` strict pair has the displayed conditional law
given the non-amplitude initialization environment. -/
theorem initialization_sourceDirectTaylorH10StrictProjectedAmplitudePair_hasCondDistrib
    (n r M : ℕ) (tau : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        sourceDirectTaylorH10StrictProjectedAmplitudePair
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel n r M tau)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hindependent :=
    initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
      n r
  simpa only [initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel]
    using
    IndepFun.hasCondDistrib_parametric_map hindependent henvironment
      (measurable_initializationStandardizedOutputAmplitudeEuclideanVector_h10 n r)
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceDirectTaylorH10StrictProjectedAmplitudePair ex.1 M tau ex.2)
      (measurable_sourceDirectTaylorH10StrictProjectedAmplitudePair n r M tau)

/-- Every fiber of the direct-Taylor `H^10` strict-cutoff kernel is the
pushforward of the standardized amplitude law by its fixed orthogonal pair. -/
theorem initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel_apply
    (n r M : ℕ) (tau : ℝ) (e : NonAmplitudeEnvironment n r) :
    initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
      n r M tau e =
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)).map
        (sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau) := by
  ext s hs
  rw [initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel,
    Kernel.map_apply' _
      (measurable_sourceDirectTaylorH10StrictProjectedAmplitudePair n r M tau) e hs,
    Kernel.id_prod_apply' _ e
      ((measurable_sourceDirectTaylorH10StrictProjectedAmplitudePair n r M tau) hs),
    Kernel.const_apply]
  change ((initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      ((sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau) ⁻¹' s) = _
  have hpair : Measurable (sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau) := by
    unfold sourceDirectTaylorH10StrictProjectedAmplitudePair
    exact
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau)).continuous.measurable).prodMk
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighComplementMatrix e M tau)).continuous.measurable)
  exact (Measure.map_apply hpair hs).symm

private theorem indepFun_fst_snd_map_directTaylorH10_pair {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (mu : Measure Ω) [IsFiniteMeasure mu] (X : Ω → A) (Y : Ω → B)
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y mu) :
    IndepFun Prod.fst Prod.snd (mu.map fun omega ↦ (X omega, Y omega)) := by
  have hpair : Measurable (fun omega ↦ (X omega, Y omega)) := hX.prodMk hY
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  calc
    (mu.map (fun omega ↦ (X omega, Y omega))).map (fun p ↦ (p.1, p.2)) =
        mu.map (fun omega ↦ (X omega, Y omega)) := by
          rw [Measure.map_map (by fun_prop) hpair]
          rfl
    _ = (mu.map X).prod (mu.map Y) :=
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
    _ = ((mu.map (fun omega ↦ (X omega, Y omega))).map Prod.fst).prod
        ((mu.map (fun omega ↦ (X omega, Y omega))).map Prod.snd) := by
          congr 1
          · rw [Measure.map_map measurable_fst hpair]
            rfl
          · rw [Measure.map_map measurable_snd hpair]
            rfl

/-- The two coordinates of every direct-Taylor `H^10` strict-cutoff kernel
fiber are independent. -/
theorem initialization_directTaylorH10StrictProjectedAmplitudePairKernel_fiber_indep
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (tau : ℝ)
    (e : NonAmplitudeEnvironment n r) :
    IndepFun Prod.fst Prod.snd
      (initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
        n r M tau e) := by
  rw [initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel_apply
    n r M tau e]
  apply indepFun_fst_snd_map_directTaylorH10_pair
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
    (fun xi ↦ (sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau xi).fst)
    (fun xi ↦ (sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau xi).snd)
  · simpa only [sourceDirectTaylorH10StrictProjectedAmplitudePair] using
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceDirectTaylorH10StrictHighProjectionMatrix (M := M) e tau)).continuous.measurable
  · simpa only [sourceDirectTaylorH10StrictProjectedAmplitudePair] using
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceDirectTaylorH10StrictHighComplementMatrix
          (M := M) e tau)).continuous.measurable
  · apply indepFun_map_of_indepFun_comp
      (measurable_initializationStandardizedOutputAmplitudeEuclideanVector_h10 n r)
    · simpa only [sourceDirectTaylorH10StrictProjectedAmplitudePair] using
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighProjectionMatrix
            (M := M) e tau)).continuous.measurable
    · simpa only [sourceDirectTaylorH10StrictProjectedAmplitudePair] using
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighComplementMatrix
            (M := M) e tau)).continuous.measurable
    · simpa only [Function.comp_def] using
        initialization_sourceDirectTaylorH10StrictProjectedAmplitudePair_indepFun
          hn e M tau

/-- Given the non-amplitude environment and strict-high amplitude, the
direct-Taylor `H^10` complement has the explicit conditional fiber law. -/
theorem
    initialization_sourceDirectTaylorH10StrictHighComplement_hasCondDistrib_given_environment_high
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (tau : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        (sourceDirectTaylorH10StrictProjectedAmplitudePair
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).snd)
      (fun z : InitializationCoordinate n r → ℝ ↦
        (nonAmplitudeEnvironmentTuple n r z,
          (sourceDirectTaylorH10StrictProjectedAmplitudePair
            (nonAmplitudeEnvironmentTuple n r z) M tau
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst))
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
          n r M tau).snd)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let environment := nonAmplitudeEnvironmentTuple n r
  let pair := fun z : InitializationCoordinate n r → ℝ ↦
    sourceDirectTaylorH10StrictProjectedAmplitudePair (environment z) M tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let kappa := initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
    n r M tau
  let _ : IsProbabilityMeasure mu := by
    dsimp [mu]
    infer_instance
  let _ : IsProbabilityMeasure
      (mu.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (measurable_initializationStandardizedOutputAmplitudeEuclideanVector_h10 n r).aemeasurable
  let _ : IsMarkovKernel kappa := by
    dsimp [kappa, initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceDirectTaylorH10StrictProjectedAmplitudePair n r M tau)
  have hconditional : HasCondDistrib pair environment kappa mu := by
    simpa only [pair, environment, kappa, mu] using
      initialization_sourceDirectTaylorH10StrictProjectedAmplitudePair_hasCondDistrib n r M tau
  simpa only [pair, environment, kappa, mu] using
    HasCondDistrib.snd_given_fst_of_fiber_indep mu environment pair kappa hconditional
      (fun e ↦
        initialization_directTaylorH10StrictProjectedAmplitudePairKernel_fiber_indep hn M tau e)

end

end MMNNTrain
