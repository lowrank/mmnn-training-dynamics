import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceOuterWeightNormalGaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

noncomputable def outerWeightTangentialProjection (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    OuterWeightRowEuclideanSpace r →L[ℝ] OuterWeightRowEuclideanSpace r := by
  let _ : CompleteSpace V := FiniteDimensional.complete ℝ V
  exact V.starProjection

private theorem covariance_initializationOuterWeightRow_coordinate {n r : ℕ}
    (k : Fin n) (i j : Fin r) :
    cov[fun z : InitializationCoordinate n r → ℝ => z (.outerWeight k i),
      fun z : InitializationCoordinate n r → ℝ => z (.outerWeight k j);
      initializationProbabilitySpace n r] =
      if i = j then (outerWeightVariance r : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, covariance_self (measurable_pi_apply _).aemeasurable,
      initialization_outerWeight_variance]
  · rw [ite_eq_right hij]
    have hrow : iIndepFun (fun i (z : InitializationCoordinate n r → ℝ) =>
        z (.outerWeight k i)) (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) := by
      apply (initialization_iIndepFun n r).precomp
      intro i j hij
      injection hij
    exact (hrow.indepFun hij).covariance_eq_zero
      ((initialization_outerWeight_hasLaw n r k i).hasGaussianLaw.memLp_two)
      ((initialization_outerWeight_hasLaw n r k j).hasGaussianLaw.memLp_two)

private theorem covariance_initializationOuterWeightRowEuclidean_inner {n r : ℕ}
    (k : Fin n) (u v : OuterWeightRowEuclideanSpace r) :
    cov[fun z => inner ℝ u (initializationOuterWeightRowEuclideanVector n r k z),
      fun z => inner ℝ v (initializationOuterWeightRowEuclideanVector n r k z);
      initializationProbabilitySpace n r] =
      (outerWeightVariance r : ℝ) * inner ℝ u v := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => z (.outerWeight k i)
  have hX : ∀ i, MemLp (X i) 2 μ := fun i =>
    (initialization_outerWeight_hasLaw n r k i).hasGaussianLaw.memLp_two
  have hξ : MemLp (initializationOuterWeightRowEuclideanVector n r k) 2 μ :=
    (initialization_outerWeightRowVector_hasGaussianLaw n r k).map_fun
      (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap |>.memLp_two
  have hξmap : MemLp id 2 (μ.map (initializationOuterWeightRowEuclideanVector n r k)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      ((initialization_outerWeightRowVector_hasGaussianLaw n r k).map_fun
        (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap).aemeasurable).2 hξ
  calc
    cov[fun z => inner ℝ u (initializationOuterWeightRowEuclideanVector n r k z),
        fun z => inner ℝ v (initializationOuterWeightRowEuclideanVector n r k z); μ] =
        covarianceBilin (μ.map (initializationOuterWeightRowEuclideanVector n r k)) u v := by
          rw [covarianceBilin_apply_eq_cov hξmap]
          exact (covariance_map_fun (by fun_prop) (by fun_prop)
            ((initialization_outerWeightRowVector_hasGaussianLaw n r k).map_fun
              (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap).aemeasurable).symm
    _ = ∑ i, ∑ j, u i * v j * cov[X i, X j; μ] := by
      change covarianceBilin (μ.map (fun z => WithLp.toLp 2 (X · z))) u v = _
      simpa [X] using covarianceBilin_apply_pi hX u v
    _ = (outerWeightVariance r : ℝ) * inner ℝ u v := by
      dsimp only [μ, X]
      simp_rw [covariance_initializationOuterWeightRow_coordinate]
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      calc
        ∑ i, ∑ j, u i * v j * (if i = j then (outerWeightVariance r : ℝ) else 0) =
            ∑ i, u i * v i * (outerWeightVariance r : ℝ) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [show (fun j => u i * v j *
                  (if i = j then (outerWeightVariance r : ℝ) else 0)) =
                  fun j => if i = j then u i * v j * (outerWeightVariance r : ℝ) else 0 by
                    funext j
                    split_ifs <;> ring]
              simp
        _ = (outerWeightVariance r : ℝ) * ∑ i, u i * v i := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring

theorem initializationOuterWeightTangentialNormal_pair_hasGaussianLaw {n r : ℕ}
    (k : Fin n) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    HasGaussianLaw
      (fun z =>
        (outerWeightTangentialProjection r V (initializationOuterWeightRowEuclideanVector n r k z),
          outerWeightNormalProjection r V (initializationOuterWeightRowEuclideanVector n r k z)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact ((initialization_outerWeightRowVector_hasGaussianLaw n r k).map_fun
    (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap).map_fun
      ((outerWeightTangentialProjection r V).prod (outerWeightNormalProjection r V))

theorem covariance_initializationOuterWeightTangentialNormal_inner {n r : ℕ}
    (k : Fin n) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (u v : OuterWeightRowEuclideanSpace r) :
    cov[fun z => inner ℝ u
        (outerWeightTangentialProjection r V (initializationOuterWeightRowEuclideanVector n r k z)),
      fun z => inner ℝ v
        (outerWeightNormalProjection r V (initializationOuterWeightRowEuclideanVector n r k z));
      initializationProbabilitySpace n r] = 0 := by
  rw [show (fun z => inner ℝ u
      (outerWeightTangentialProjection r V (initializationOuterWeightRowEuclideanVector n r k z))) =
      fun z => inner ℝ (outerWeightTangentialProjection r V u)
        (initializationOuterWeightRowEuclideanVector n r k z) by
        funext z
        simp only [outerWeightTangentialProjection]
        exact (Submodule.inner_starProjection_left_eq_right V u
          (initializationOuterWeightRowEuclideanVector n r k z)).symm]
  rw [show (fun z => inner ℝ v
      (outerWeightNormalProjection r V (initializationOuterWeightRowEuclideanVector n r k z))) =
      fun z => inner ℝ (outerWeightNormalProjection r V v)
        (initializationOuterWeightRowEuclideanVector n r k z) by
        funext z
        simp only [outerWeightNormalProjection]
        exact (Submodule.inner_starProjection_left_eq_right (Vᗮ) v
          (initializationOuterWeightRowEuclideanVector n r k z)).symm]
  rw [covariance_initializationOuterWeightRowEuclidean_inner]
  rw [Submodule.inner_right_of_mem_orthogonal
    (by
      simp only [outerWeightTangentialProjection]
      exact Submodule.starProjection_apply_mem V u)
    (by
      simp only [outerWeightNormalProjection]
      exact Submodule.starProjection_apply_mem (Vᗮ) v), mul_zero]

theorem initializationOuterWeightTangentialNormal_indepFun {n r : ℕ}
    (k : Fin n) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    IndepFun
      (fun z => outerWeightTangentialProjection r V
        (initializationOuterWeightRowEuclideanVector n r k z))
      (fun z => outerWeightNormalProjection r V
        (initializationOuterWeightRowEuclideanVector n r k z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  refine (initializationOuterWeightTangentialNormal_pair_hasGaussianLaw k V).indepFun_of_covariance_inner
    ?_
  exact covariance_initializationOuterWeightTangentialNormal_inner k V

end

end MMNNTrain
