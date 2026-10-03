import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionSpectralCutoff
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeProjectedGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
The conditional Gaussian law for the measurable strict spectral split of the
actual finite Hilbert compression.

The continuous cutoff from `InitializationActualCompressionSpectralCutoff`
produces a measurable strict-high projector and its orthogonal complement.
This module packages their two Gaussian images into a conditional kernel over
the non-amplitude initialization environment.  Unlike the older hard
high/small/null split, the required joint measurability is proved here from
the measurable matrix fields themselves.  The equality eigenspace at the
cutoff stays in the complementary component throughout.

The only remaining use of this interface is analytic: a later reference-field
or tail argument must identify which measurable functional of the two
conditionally independent Gaussian components it needs.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The two exact Euclidean images of a standardized amplitude under the
measurable strict-high cutoff projector and its complement.  We use the
bundled matrix action so joint measurability follows directly from the
continuous matrix-action map. -/
noncomputable def sourceActualCompressionStrictProjectedAmplitudePair {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n × InitialAmplitudeEuclideanSpace n :=
  fun xi ↦
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau) xi,
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau) xi)

/-- The bundled pair agrees componentwise with the linear actions used by the
deterministic strict-high and complementary compression estimates. -/
theorem sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceActualCompressionStrictProjectedAmplitudePair e M tau xi =
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi,
        (sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin xi) := by
  rfl

/-- The strict cutoff pair is jointly measurable in the frozen environment
and the standardized Euclidean amplitude. -/
theorem measurable_sourceActualCompressionStrictProjectedAmplitudePair
    (n r M : ℕ) (tau : ℝ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceActualCompressionStrictProjectedAmplitudePair ex.1 M tau ex.2) := by
  have hhigh : Measurable (fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) ex.1 tau) ex.2) := by
    let g : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) := fun p ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) p.1 p.2
    have hg : Continuous g := by
      dsimp [g]
      exact Matrix.continuous_uncurry_toEuclideanCLM
    have hinput : Measurable (fun ex : NonAmplitudeEnvironment n r ×
        InitialAmplitudeEuclideanSpace n ↦
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) ex.1 tau, ex.2)) :=
      ((measurable_sourceActualCompressionStrictHighProjectionMatrix
        (n := n) (r := r) (M := M) tau).comp measurable_fst).prodMk measurable_snd
    change Measurable (g ∘ fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) ex.1 tau, ex.2))
    exact hg.measurable.comp hinput
  have hcomplement : Measurable (fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) ex.1 tau) ex.2) := by
    let g : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) := fun p ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) p.1 p.2
    have hg : Continuous g := by
      dsimp [g]
      exact Matrix.continuous_uncurry_toEuclideanCLM
    have hinput : Measurable (fun ex : NonAmplitudeEnvironment n r ×
        InitialAmplitudeEuclideanSpace n ↦
        (sourceActualCompressionStrictHighComplementMatrix (M := M) ex.1 tau, ex.2)) :=
      ((measurable_sourceActualCompressionStrictHighComplementMatrix
        (n := n) (r := r) (M := M) tau).comp measurable_fst).prodMk measurable_snd
    change Measurable (g ∘ fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      (sourceActualCompressionStrictHighComplementMatrix (M := M) ex.1 tau, ex.2))
    exact hg.measurable.comp hinput
  exact hhigh.prodMk hcomplement

/-- The two strict-cutoff matrix images are jointly Gaussian at each frozen
environment. -/
theorem initialization_sourceActualCompressionStrictProjectedAmplitudePair_hasGaussianLaw
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    HasGaussianLaw
      (fun z ↦ sourceActualCompressionStrictProjectedAmplitudePair e M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau)).prod
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))

/-- The covariance of the two fixed strict-cutoff components is zero.  The
isotropic covariance of the standardized amplitude reduces this directly to
the orthogonality of the two measurable projections. -/
theorem covariance_initialization_sourceActualCompressionStrictProjectedAmplitudePair_inner
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (u v : InitialAmplitudeEuclideanSpace n) :
    cov[fun z ↦ inner ℝ u
        ((sourceActualCompressionStrictHighProjectionMatrix
          (M := M) e tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z ↦ inner ℝ v
        ((sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] = 0 := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hhigh_inner (x y : InitialAmplitudeEuclideanSpace n) :
      inner ℝ x ((sourceActualCompressionStrictHighProjectionMatrix
        (M := M) e tau).toEuclideanLin y) =
        inner ℝ ((sourceActualCompressionStrictHighProjectionMatrix
          (M := M) e tau).toEuclideanLin x) y := by
    rw [sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq]
    exact (Submodule.inner_starProjection_left_eq_right K x y).symm
  have hcomplement_inner (x y : InitialAmplitudeEuclideanSpace n) :
      inner ℝ x ((sourceActualCompressionStrictHighComplementMatrix
        (M := M) e tau).toEuclideanLin y) =
        inner ℝ ((sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin x) y := by
    rw [sourceActualCompressionStrictHighComplementMatrix, map_sub, Matrix.toLpLin_one]
    change inner ℝ x (y -
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin y) =
        inner ℝ (x -
          (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x) y
    rw [inner_sub_right, inner_sub_left, hhigh_inner]
  calc
    cov[fun z ↦ inner ℝ u
        ((sourceActualCompressionStrictHighProjectionMatrix
          (M := M) e tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z ↦ inner ℝ v
        ((sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
        cov[fun z ↦ inner ℝ ((sourceActualCompressionStrictHighProjectionMatrix
          (M := M) e tau).toEuclideanLin u)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z),
          fun z ↦ inner ℝ ((sourceActualCompressionStrictHighComplementMatrix
            (M := M) e tau).toEuclideanLin v)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z);
          initializationProbabilitySpace n r] := by
        rw [show (fun z ↦ inner ℝ u
            ((sourceActualCompressionStrictHighProjectionMatrix
              (M := M) e tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) =
            fun z ↦ inner ℝ ((sourceActualCompressionStrictHighProjectionMatrix
              (M := M) e tau).toEuclideanLin u)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) by
            funext z
            exact hhigh_inner u
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z),
          show (fun z ↦ inner ℝ v
            ((sourceActualCompressionStrictHighComplementMatrix
              (M := M) e tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) =
            fun z ↦ inner ℝ ((sourceActualCompressionStrictHighComplementMatrix
              (M := M) e tau).toEuclideanLin v)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) by
            funext z
            exact hcomplement_inner v
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)]
    _ = (1 / 3 : ℝ) * inner ℝ
        ((sourceActualCompressionStrictHighProjectionMatrix
          (M := M) e tau).toEuclideanLin u)
        ((sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin v) := by
        simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
          covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp (r := r) hn
          (ContinuousLinearMap.id ℝ (InitialAmplitudeEuclideanSpace n))
          ((sourceActualCompressionStrictHighProjectionMatrix
            (M := M) e tau).toEuclideanLin u)
          ((sourceActualCompressionStrictHighComplementMatrix
            (M := M) e tau).toEuclideanLin v)
    _ = 0 := by
      rw [inner_sourceActualCompressionStrictHighProjection_complement_apply_eq_zero]
      ring

/-- At a fixed complementary environment, the two strict-cutoff Gaussian
images are independent.  This uses only their joint Gaussian law and their
already-proved orthogonality; it is independent of any tail estimate. -/
theorem initialization_strictProjectedAmplitudePair_indepFun
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    IndepFun
      (fun z ↦ (sourceActualCompressionStrictProjectedAmplitudePair e M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst)
      (fun z ↦ (sourceActualCompressionStrictProjectedAmplitudePair e M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).snd)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  refine (initialization_sourceActualCompressionStrictProjectedAmplitudePair_hasGaussianLaw
    e M tau).indepFun_of_covariance_inner ?_
  intro u v
  change cov[fun z ↦ inner ℝ u
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
    fun z ↦ inner ℝ v
      ((sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
    initializationProbabilitySpace n r] = 0
  exact
    covariance_initialization_sourceActualCompressionStrictProjectedAmplitudePair_inner
      hn e M tau u v

/-- The explicit conditional law of the strict-high/complementary Gaussian
pair after the non-amplitude environment is exposed. -/
noncomputable def initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    (n r M : ℕ) (tau : ℝ) :
    Kernel (NonAmplitudeEnvironment n r)
      (InitialAmplitudeEuclideanSpace n × InitialAmplitudeEuclideanSpace n) :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))).map
    (fun ex ↦ sourceActualCompressionStrictProjectedAmplitudePair ex.1 M tau ex.2))

private theorem measurable_initializationStandardizedOutputAmplitudeEuclideanVector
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

/-- The joint measurable strict-cutoff pair has the displayed conditional
law given the non-amplitude initialization environment. -/
theorem initialization_sourceActualCompressionStrictProjectedAmplitudePair_hasCondDistrib
    (n r M : ℕ) (tau : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        sourceActualCompressionStrictProjectedAmplitudePair
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M tau)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hindependent :=
    initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
      n r
  simpa only [initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel]
    using IndepFun.hasCondDistrib_parametric_map
      hindependent
      henvironment (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r)
    (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceActualCompressionStrictProjectedAmplitudePair ex.1 M tau ex.2)
      (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau)

private theorem measurable_sourceActualCompressionStrictProjectedAmplitudePair_fixed
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    Measurable (sourceActualCompressionStrictProjectedAmplitudePair e M tau) := by
  unfold sourceActualCompressionStrictProjectedAmplitudePair
  exact
    (
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau)).continuous.measurable
    ).prodMk
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)).continuous.measurable)

/-- Every fiber of the strict-cutoff conditional kernel is exactly the
pushforward of the standardized amplitude law by the corresponding fixed
orthogonal pair. -/
theorem initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel_apply
    (n r M : ℕ) (tau : ℝ) (e : NonAmplitudeEnvironment n r) :
    initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
      n r M tau e =
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)).map
        (sourceActualCompressionStrictProjectedAmplitudePair e M tau) := by
  ext s hs
  rw [initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel,
    Kernel.map_apply' _
      (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau) e hs,
    Kernel.id_prod_apply' _ e
      ((measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau) hs),
    Kernel.const_apply]
  change ((initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      ((sourceActualCompressionStrictProjectedAmplitudePair e M tau) ⁻¹' s) = _
  have hpair := measurable_sourceActualCompressionStrictProjectedAmplitudePair_fixed e M tau
  exact (Measure.map_apply hpair hs).symm

private theorem indepFun_fst_snd_map_pair {Ω A B : Type*}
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

/-- The two components of every strict-cutoff kernel fiber are independent.
This is a literal conditional-fiber statement, not merely an independence
claim under the original initialization law. -/
theorem
    initialization_strictProjectedAmplitudePairKernel_fiber_indep
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (tau : ℝ)
    (e : NonAmplitudeEnvironment n r) :
    IndepFun Prod.fst Prod.snd
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M tau e) := by
  rw [initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel_apply
    n r M tau e]
  apply indepFun_fst_snd_map_pair
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
    (fun xi ↦ (sourceActualCompressionStrictProjectedAmplitudePair e M tau xi).fst)
    (fun xi ↦ (sourceActualCompressionStrictProjectedAmplitudePair e M tau xi).snd)
  · simpa only [sourceActualCompressionStrictProjectedAmplitudePair] using
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau)).continuous.measurable
  · simpa only [sourceActualCompressionStrictProjectedAmplitudePair] using
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau)).continuous.measurable
  · apply indepFun_map_of_indepFun_comp
      (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r)
    · simpa only [sourceActualCompressionStrictProjectedAmplitudePair] using
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighProjectionMatrix
            (M := M) e tau)).continuous.measurable
    · simpa only [sourceActualCompressionStrictProjectedAmplitudePair] using
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix
            (M := M) e tau)).continuous.measurable
    · simpa only [Function.comp_def] using
        initialization_strictProjectedAmplitudePair_indepFun
          hn e M tau

/-- Every strict-cutoff conditional fiber is a Gaussian measure on the pair
space. -/
theorem
    initialization_strictProjectedAmplitudePairKernel_fiber_hasGaussianLaw
    (n r M : ℕ) (tau : ℝ) (e : NonAmplitudeEnvironment n r) :
    HasGaussianLaw id
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M tau e) := by
  rw [initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel_apply
    n r M tau e]
  refine ⟨?_⟩
  rw [Measure.map_id]
  have hpair := measurable_sourceActualCompressionStrictProjectedAmplitudePair_fixed e M tau
  rw [Measure.map_map hpair
    (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r)]
  simpa only [Function.comp_def] using
    (initialization_sourceActualCompressionStrictProjectedAmplitudePair_hasGaussianLaw
      e M tau).isGaussian_map

/-- After observing the non-amplitude environment and strict-high component,
the complementary Gaussian amplitude has its explicit fiber kernel.  This is
the conditional-independence interface required before the later reference
construction can charge only the complementary analytic tail. -/
theorem
    initialization_sourceActualCompressionStrictHighComplement_hasCondDistrib_given_environment_high
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (tau : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        (sourceActualCompressionStrictProjectedAmplitudePair
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).snd)
      (fun z : InitializationCoordinate n r → ℝ ↦
        (nonAmplitudeEnvironmentTuple n r z,
          (sourceActualCompressionStrictProjectedAmplitudePair
            (nonAmplitudeEnvironmentTuple n r z) M tau
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst))
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
          n r M tau).snd)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let environment := nonAmplitudeEnvironmentTuple n r
  let pair := fun z : InitializationCoordinate n r → ℝ ↦
    sourceActualCompressionStrictProjectedAmplitudePair (environment z) M tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let kappa := initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    n r M tau
  let _ : IsProbabilityMeasure mu := by
    dsimp [mu]
    infer_instance
  let _ : IsProbabilityMeasure
      (mu.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r).aemeasurable
  let _ : IsMarkovKernel kappa := by
    dsimp only [kappa,
      initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau)
  have hconditional : HasCondDistrib pair environment kappa mu := by
    simpa only [pair, environment, kappa, mu] using
      initialization_sourceActualCompressionStrictProjectedAmplitudePair_hasCondDistrib n r M tau
  simpa only [pair, environment, kappa, mu] using
    HasCondDistrib.snd_given_fst_of_fiber_indep mu environment pair kappa hconditional
      (fun e ↦
        initialization_strictProjectedAmplitudePairKernel_fiber_indep hn M tau e)

end

end MMNNTrain
