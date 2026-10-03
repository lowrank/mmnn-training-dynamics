import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowConditionalLaw
import MMNNTrain.Model.Initialization.InitializationRowVariance
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

abbrev OuterWeightRowEuclideanSpace (r : ℕ) := EuclideanSpace ℝ (Fin r)

noncomputable def initializationOuterWeightRowEuclideanVector (n r : ℕ) (k : Fin n)
    (z : InitializationCoordinate n r → ℝ) : OuterWeightRowEuclideanSpace r :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm (initializationOuterWeightRowVector n r k z)

noncomputable def outerWeightNormalProjection (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    OuterWeightRowEuclideanSpace r →L[ℝ] OuterWeightRowEuclideanSpace r := by
  let _ : CompleteSpace (Vᗮ) := FiniteDimensional.complete ℝ (Vᗮ)
  exact (Vᗮ).starProjection

noncomputable def initializationOuterWeightNormalSurrogate {n r : ℕ}
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (d : Fin n → ℝ)
    (z : InitializationCoordinate n r → ℝ) : OuterWeightRowEuclideanSpace r :=
  ∑ k, d k • outerWeightNormalProjection r V
    (initializationOuterWeightRowEuclideanVector n r k z)

noncomputable def initializationOuterWeightNormalScalarSurrogate {n r : ℕ}
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (d : Fin n → ℝ)
    (u : OuterWeightRowEuclideanSpace r) (z : InitializationCoordinate n r → ℝ) : ℝ :=
  ∑ k, ∑ i, d k * (outerWeightNormalProjection r V u) i * z (.outerWeight k i)

theorem initializationOuterWeightNormalSurrogate_apply {n r : ℕ}
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (d : Fin n → ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationOuterWeightNormalSurrogate V d z =
      ∑ k, d k • outerWeightNormalProjection r V
        (initializationOuterWeightRowEuclideanVector n r k z) := rfl

theorem inner_initializationOuterWeightNormalSurrogate_eq_scalar {n r : ℕ}
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (d : Fin n → ℝ)
    (u : OuterWeightRowEuclideanSpace r) (z : InitializationCoordinate n r → ℝ) :
    inner ℝ u (initializationOuterWeightNormalSurrogate V d z) =
      initializationOuterWeightNormalScalarSurrogate V d u z := by
  rw [initializationOuterWeightNormalSurrogate_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_right]
  rw [show inner ℝ u
      (outerWeightNormalProjection r V (initializationOuterWeightRowEuclideanVector n r k z)) =
      inner ℝ (outerWeightNormalProjection r V u)
        (initializationOuterWeightRowEuclideanVector n r k z) by
        simp only [outerWeightNormalProjection]
        exact (Submodule.inner_starProjection_left_eq_right (Vᗮ) u
          (initializationOuterWeightRowEuclideanVector n r k z)).symm]
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change d k * (∑ i, (outerWeightNormalProjection r V u) i * z (.outerWeight k i)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem initializationOuterWeightNormalScalarSurrogate_hasGaussianLaw {n r : ℕ}
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (d : Fin n → ℝ)
    (u : OuterWeightRowEuclideanSpace r) :
    HasGaussianLaw (initializationOuterWeightNormalScalarSurrogate V d u)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let a : Fin r → ℝ := fun i => (outerWeightNormalProjection r V u) i
  have hRaw : iIndepFun (fun (p : Fin n × Fin r)
      (z : InitializationCoordinate n r → ℝ) => z (.outerWeight p.1 p.2)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro p q hpq
    injection hpq with h1 h2
    exact Prod.ext h1 h2
  have hScaled : iIndepFun (fun (p : Fin n × Fin r)
      (z : InitializationCoordinate n r → ℝ) =>
      (d p.1 * a p.2) * z (.outerWeight p.1 p.2)) μ := by
    change iIndepFun (fun (p : Fin n × Fin r) => (fun x => (d p.1 * a p.2) * x) ∘
      fun z : InitializationCoordinate n r → ℝ => z (.outerWeight p.1 p.2)) μ
    exact hRaw.comp (fun (p : Fin n × Fin r) x => (d p.1 * a p.2) * x)
      (fun (p : Fin n × Fin r) => measurable_const_mul (d p.1 * a p.2))
  change HasGaussianLaw (fun z => ∑ k, ∑ i,
    (d k * a i) * z (.outerWeight k i)) μ
  have hGaussian := hScaled.hasGaussianLaw_fun_sum (fun (p : Fin n × Fin r) =>
      (initialization_outerWeight_hasLaw n r p.1 p.2).hasGaussianLaw.fun_smul
        (d p.1 * a p.2))
  refine hGaussian.congr ?_
  filter_upwards with z
  rw [← Finset.univ_product_univ, Finset.sum_product]
  rfl

end

end MMNNTrain
