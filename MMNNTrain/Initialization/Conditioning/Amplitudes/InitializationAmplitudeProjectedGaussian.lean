import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeThresholdContraction
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
Fixed spectral projections of the standardized initialization Gaussian.

All projectors here are deterministic once the non-amplitude environment is
fixed.  The analytic compression event remains separate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem covariance_initializationStandardizedOutputAmplitude_coordinate
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin n) :
    cov[fun z => initializationStandardizedOutputAmplitudeVector n r z i,
      fun z => initializationStandardizedOutputAmplitudeVector n r z j;
      initializationProbabilitySpace n r] = if i = j then (1 / 3 : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl,
      covariance_self (initialization_standardizedOutputAmplitude_hasLaw n r hn i).aemeasurable,
      (initialization_standardizedOutputAmplitude_hasLaw n r hn i).variance_eq,
      variance_id_gaussianReal]
    norm_num
  · rw [ite_eq_right hij]
    exact (initialization_standardizedOutputAmplitude_iIndepFun n r).indepFun hij |>.covariance_eq_zero
      ((initialization_standardizedOutputAmplitude_hasLaw n r hn i).hasGaussianLaw.memLp_two)
      ((initialization_standardizedOutputAmplitude_hasLaw n r hn j).hasGaussianLaw.memLp_two)

private theorem covariance_initializationStandardizedOutputAmplitudeEuclidean_inner
    {n r : ℕ} (hn : n ≠ 0) (u v : InitialAmplitudeEuclideanSpace n) :
    cov[fun z => inner ℝ u (initializationStandardizedOutputAmplitudeEuclideanVector n r z),
      fun z => inner ℝ v (initializationStandardizedOutputAmplitudeEuclideanVector n r z);
      initializationProbabilitySpace n r] =
      (1 / 3 : ℝ) * inner ℝ u v := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => initializationStandardizedOutputAmplitudeVector n r z i
  have hX : ∀ i, MemLp (X i) 2 μ := fun i =>
    (initialization_standardizedOutputAmplitude_hasLaw n r hn i).hasGaussianLaw.memLp_two
  have hξ : MemLp (initializationStandardizedOutputAmplitudeEuclideanVector n r) 2 μ :=
    (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).memLp_two
  have hξmap : MemLp id 2 (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable).2 hξ
  calc
    cov[fun z => inner ℝ u (initializationStandardizedOutputAmplitudeEuclideanVector n r z),
        fun z => inner ℝ v (initializationStandardizedOutputAmplitudeEuclideanVector n r z); μ] =
      covarianceBilin (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) u v := by
        rw [covarianceBilin_apply_eq_cov hξmap]
        exact (covariance_map_fun (by fun_prop) (by fun_prop)
          (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable).symm
    _ = ∑ i, ∑ j, u i * v j * cov[X i, X j; μ] := by
      change covarianceBilin (μ.map (fun z => WithLp.toLp 2 (X · z))) u v = _
      simpa [X] using
        (covarianceBilin_apply_pi hX u v)
    _ = (1 / 3 : ℝ) * inner ℝ u v := by
      dsimp only [μ, X]
      simp_rw [covariance_initializationStandardizedOutputAmplitude_coordinate hn]
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      calc
        ∑ i, ∑ j, u i * v j * (if i = j then (1 / 3 : ℝ) else 0) =
          ∑ i, u i * v i * (1 / 3 : ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [show (fun j => u i * v j * (if i = j then (1 / 3 : ℝ) else 0)) =
                fun j => if i = j then u i * v j * (1 / 3 : ℝ) else 0 by
              funext j
              split_ifs <;> ring]
            simp
        _ = (1 / 3 : ℝ) * ∑ i, u i * v i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring

/-- A continuous linear image of the standardized amplitude vector has
covariance one third of its deterministic Gram operator.  This is the exact
Gaussian covariance bridge used by the source point/chord construction; it
does not assert a lower spectral bound for that operator. -/
theorem covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp
    {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (hn : n ≠ 0)
    (L : InitialAmplitudeEuclideanSpace n →L[ℝ] F) (a b : F) :
    cov[fun z => inner ℝ a
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z => inner ℝ b
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      (1 / 3 : ℝ) * inner ℝ a
        (L (ContinuousLinearMap.adjoint L b)) := by
  calc
    cov[fun z => inner ℝ a
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
        fun z => inner ℝ b
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
        initializationProbabilitySpace n r] =
        cov[fun z => inner ℝ (ContinuousLinearMap.adjoint L a)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z),
          fun z => inner ℝ (ContinuousLinearMap.adjoint L b)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z);
          initializationProbabilitySpace n r] := by
          congr 1 <;> funext z <;>
            rw [ContinuousLinearMap.adjoint_inner_left]
    _ = (1 / 3 : ℝ) * inner ℝ (ContinuousLinearMap.adjoint L a)
          (ContinuousLinearMap.adjoint L b) := by
      exact covariance_initializationStandardizedOutputAmplitudeEuclidean_inner hn _ _
    _ = (1 / 3 : ℝ) * inner ℝ a (L (ContinuousLinearMap.adjoint L b)) := by
      rw [ContinuousLinearMap.adjoint_inner_left]

/-- The three deterministic source spectral projectors, indexed in the order
high, small, and null. -/
noncomputable def sourceThresholdSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    Fin 3 → InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n :=
  ![sourceHighSingularProjection e M τ, sourceSmallSingularProjection e M τ,
    sourceNullSingularProjection e M]

/-- The standardized Euclidean amplitude vector remains independent of the
complete complementary initialization tuple. -/
theorem initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
    (n r : ℕ) :
    IndepFun (initializationStandardizedOutputAmplitudeEuclideanVector n r)
      (nonAmplitudeEnvironmentTuple n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let L : (Fin n → ℝ) →L[ℝ] InitialAmplitudeEuclideanSpace n :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
      (initialAmplitudeStandardizationContinuousLinearMap n)
  have h := (initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple n r).comp
    L.continuous.measurable measurable_id
  refine h.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall fun _ => rfl)
  intro z
  rfl

private noncomputable def sourceThresholdSingularSubspace {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    Fin 3 → Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
  ![sourceHighSingularSubspace e M τ, sourceSmallSingularSubspace e M τ,
    sourceNullSingularSubspace e M]

private theorem sourceThresholdSingularProjection_apply_mem {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) (i : Fin 3)
    (x : InitialAmplitudeEuclideanSpace n) :
    sourceThresholdSingularProjection e M τ i x ∈
      sourceThresholdSingularSubspace e M τ i := by
  fin_cases i
  · simp [sourceThresholdSingularProjection, sourceThresholdSingularSubspace,
      sourceHighSingularProjection]
  · simp [sourceThresholdSingularProjection, sourceThresholdSingularSubspace,
      sourceSmallSingularProjection]
  · simp [sourceThresholdSingularProjection, sourceThresholdSingularSubspace,
      sourceNullSingularProjection]

private theorem sourceThresholdSingularSubspace_orthogonal {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (i j : Fin 3) (hij : i ≠ j) :
    sourceThresholdSingularSubspace e M τ i ⟂ sourceThresholdSingularSubspace e M τ j := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · simpa [sourceThresholdSingularSubspace] using
      sourceHighSingularSubspace_orthogonal_small e M τ
  · simpa [sourceThresholdSingularSubspace] using
      sourceHighSingularSubspace_orthogonal_null e M hτ
  · simpa [sourceThresholdSingularSubspace] using
      (sourceHighSingularSubspace_orthogonal_small e M τ).symm
  · exact False.elim (hij rfl)
  · simpa [sourceThresholdSingularSubspace] using
      sourceSmallSingularSubspace_orthogonal_null e M τ
  · simpa [sourceThresholdSingularSubspace] using
      (sourceHighSingularSubspace_orthogonal_null e M hτ).symm
  · simpa [sourceThresholdSingularSubspace] using
      (sourceSmallSingularSubspace_orthogonal_null e M τ).symm
  · exact False.elim (hij rfl)

/-- The joint Gaussian law of the three fixed spectral images of the
standardized amplitude vector. -/
theorem initialization_sourceThresholdProjectedAmplitude_hasGaussianLaw
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    HasGaussianLaw
      (fun z i => sourceThresholdSingularProjection e M τ i
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun
    (ContinuousLinearMap.pi (sourceThresholdSingularProjection e M τ))

private theorem sourceThresholdSingularProjection_inner {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) (i : Fin 3)
    (u v : InitialAmplitudeEuclideanSpace n) :
    inner ℝ u (sourceThresholdSingularProjection e M τ i v) =
      inner ℝ (sourceThresholdSingularProjection e M τ i u) v := by
  fin_cases i
  · simpa [sourceThresholdSingularProjection, sourceHighSingularProjection] using
      (Submodule.inner_starProjection_left_eq_right
        (sourceHighSingularSubspace e M τ) u v).symm
  · simpa [sourceThresholdSingularProjection, sourceSmallSingularProjection] using
      (Submodule.inner_starProjection_left_eq_right
        (sourceSmallSingularSubspace e M τ) u v).symm
  · simpa [sourceThresholdSingularProjection, sourceNullSingularProjection] using
      (Submodule.inner_starProjection_left_eq_right
        (sourceNullSingularSubspace e M) u v).symm

/-- Covariance of any two fixed spectral images, in the source's exact
variance normalization. -/
theorem covariance_sourceThresholdProjectedAmplitude_inner
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ)
    (i j : Fin 3) (u v : InitialAmplitudeEuclideanSpace n) :
    cov[fun z => inner ℝ u (sourceThresholdSingularProjection e M τ i
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z => inner ℝ v (sourceThresholdSingularProjection e M τ j
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      (1 / 3 : ℝ) * inner ℝ (sourceThresholdSingularProjection e M τ i u)
        (sourceThresholdSingularProjection e M τ j v) := by
  simpa only [sourceThresholdSingularProjection_inner] using
    covariance_initializationStandardizedOutputAmplitudeEuclidean_inner hn
      (sourceThresholdSingularProjection e M τ i u)
      (sourceThresholdSingularProjection e M τ j v)

/-- Fixed high, small, and null spectral images of the standardized amplitude
Gaussian are mutually independent at a positive threshold. -/
theorem initialization_sourceThresholdProjectedAmplitude_iIndepFun
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (τ : ℝ) (hτ : 0 < τ) :
    iIndepFun
      (fun i z => sourceThresholdSingularProjection e M τ i
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  refine HasGaussianLaw.iIndepFun_of_covariance_inner
    (initialization_sourceThresholdProjectedAmplitude_hasGaussianLaw e M τ) ?_
  intro i j hij u v
  rw [covariance_sourceThresholdProjectedAmplitude_inner hn e M τ i j]
  rw [(sourceThresholdSingularSubspace_orthogonal e M τ hτ i j hij).inner_eq
    (sourceThresholdSingularProjection_apply_mem e M τ i u)
    (sourceThresholdSingularProjection_apply_mem e M τ j v), mul_zero]

end

end MMNNTrain
