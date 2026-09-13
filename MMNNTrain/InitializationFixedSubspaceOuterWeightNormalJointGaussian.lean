import MMNNTrain.InitializationFixedSubspaceOuterWeightNormalGaussian

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

theorem initializationOuterWeightNormalScalarSurrogate_pair_hasGaussianLaw {n r : ℕ}
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (d : Fin n → ℝ)
    (u v : OuterWeightRowEuclideanSpace r) :
    HasGaussianLaw
      (fun z => (initializationOuterWeightNormalScalarSurrogate V d u z,
        initializationOuterWeightNormalScalarSurrogate V d v z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let a : Fin r → ℝ := fun i => (outerWeightNormalProjection r V u) i
  let b : Fin r → ℝ := fun i => (outerWeightNormalProjection r V v) i
  have hRaw : iIndepFun (fun (p : Fin n × Fin r)
      (z : InitializationCoordinate n r → ℝ) => z (.outerWeight p.1 p.2)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro p q hpq
    injection hpq with h1 h2
    exact Prod.ext h1 h2
  have hScaled : iIndepFun (fun (p : Fin n × Fin r)
      (z : InitializationCoordinate n r → ℝ) =>
      ((d p.1 * a p.2) * z (.outerWeight p.1 p.2),
        (d p.1 * b p.2) * z (.outerWeight p.1 p.2))) μ := by
    change iIndepFun (fun (p : Fin n × Fin r) =>
      (fun x => ((d p.1 * a p.2) * x, (d p.1 * b p.2) * x)) ∘
        fun z : InitializationCoordinate n r → ℝ => z (.outerWeight p.1 p.2)) μ
    exact hRaw.comp (fun (p : Fin n × Fin r) x =>
      ((d p.1 * a p.2) * x, (d p.1 * b p.2) * x))
      (fun p => (measurable_const_mul (d p.1 * a p.2)).prodMk
        (measurable_const_mul (d p.1 * b p.2)))
  change HasGaussianLaw (fun z =>
    (∑ k, ∑ i, (d k * a i) * z (.outerWeight k i),
      ∑ k, ∑ i, (d k * b i) * z (.outerWeight k i))) μ
  have hGaussian := hScaled.hasGaussianLaw_fun_sum (fun (p : Fin n × Fin r) =>
    (initialization_outerWeight_hasLaw n r p.1 p.2).hasGaussianLaw.map
      ((ContinuousLinearMap.lsmul ℝ ℝ (d p.1 * a p.2)).prod
        (ContinuousLinearMap.lsmul ℝ ℝ (d p.1 * b p.2))))
  refine hGaussian.congr ?_
  filter_upwards with z
  rw [← Finset.univ_product_univ, Finset.sum_product]
  change ∑ k, ∑ i,
      ((d k * a i) * z (.outerWeight k i), (d k * b i) * z (.outerWeight k i)) = _
  apply Prod.ext
  · simp_rw [Prod.fst_sum]
  · simp_rw [Prod.snd_sum]

end

end MMNNTrain
