import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceOuterWeightNormalVariance

/-!
Exact deterministic cross-covariance of two fixed-subspace outer normal
surrogates.  No environment-dependent or conditional statement is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Two fixed-subspace scalar normal surrogates have covariance given by the
row-weight inner product times the normal projected test-vector inner product. -/
theorem initializationOuterWeightNormalScalarSurrogate_covariance {n r : ℕ}
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (d e : Fin n → ℝ)
    (u v : OuterWeightRowEuclideanSpace r) :
    cov[initializationOuterWeightNormalScalarSurrogate V d u,
      initializationOuterWeightNormalScalarSurrogate V e v;
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
      (outerWeightVariance r : ℝ) * (∑ k, d k * e k) *
        inner ℝ (outerWeightNormalProjection r V u) (outerWeightNormalProjection r V v) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let a : Fin r → ℝ := fun i => (outerWeightNormalProjection r V u) i
  let b : Fin r → ℝ := fun i => (outerWeightNormalProjection r V v) i
  let X : Fin n × Fin r → (InitializationCoordinate n r → ℝ) → ℝ := fun p z =>
    (d p.1 * a p.2) * z (.outerWeight p.1 p.2)
  let Y : Fin n × Fin r → (InitializationCoordinate n r → ℝ) → ℝ := fun p z =>
    (e p.1 * b p.2) * z (.outerWeight p.1 p.2)
  have hRaw : iIndepFun (fun (p : Fin n × Fin r)
      (z : InitializationCoordinate n r → ℝ) => z (.outerWeight p.1 p.2)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro p q hpq
    injection hpq with h1 h2
    exact Prod.ext h1 h2
  have hRawMem (p : Fin n × Fin r) : MemLp
      (fun z : InitializationCoordinate n r → ℝ => z (.outerWeight p.1 p.2)) 2 μ :=
    (initialization_outerWeight_hasSubgaussianMGF n r p.1 p.2).memLp 2
  have hX (p : Fin n × Fin r) : MemLp (X p) 2 μ := by
    exact hRawMem p |>.const_mul _
  have hY (p : Fin n × Fin r) : MemLp (Y p) 2 μ := by
    exact hRawMem p |>.const_mul _
  have hab_inner : ∑ i, a i * b i =
      inner ℝ (outerWeightNormalProjection r V u) (outerWeightNormalProjection r V v) := by
    dsimp [a, b]
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.inner_apply]
  change cov[(fun z : InitializationCoordinate n r → ℝ => ∑ k, ∑ i,
    (d k * a i) * z (.outerWeight k i)), (fun z => ∑ k, ∑ i,
    (e k * b i) * z (.outerWeight k i)); μ] = _
  calc
    cov[(fun z : InitializationCoordinate n r → ℝ => ∑ k, ∑ i,
        (d k * a i) * z (.outerWeight k i)), (fun z => ∑ k, ∑ i,
        (e k * b i) * z (.outerWeight k i)); μ] =
        cov[∑ p : Fin n × Fin r, X p, ∑ p : Fin n × Fin r, Y p; μ] := by
          congr 1 <;> funext z
          · rw [← Finset.univ_product_univ, Finset.sum_product]
            simp only [Finset.sum_apply, X]
          · rw [← Finset.univ_product_univ, Finset.sum_product]
            simp only [Finset.sum_apply, Y]
    _ = ∑ p : Fin n × Fin r, ∑ q : Fin n × Fin r, cov[X p, Y q; μ] :=
      covariance_sum_sum hX hY
    _ = ∑ p : Fin n × Fin r,
        (d p.1 * a p.2) * (e p.1 * b p.2) * (outerWeightVariance r : ℝ) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_eq_single p]
          · dsimp [X, Y]
            have hmeas :=
              (initialization_outerWeight_hasSubgaussianMGF n r p.1 p.2).aemeasurable
            rw [covariance_const_mul_left, covariance_const_mul_right,
              covariance_self hmeas,
              initialization_outerWeight_variance]
            ring
          · intro q _ hpq
            dsimp [X, Y]
            rw [covariance_const_mul_left, covariance_const_mul_right,
              (hRaw.indepFun hpq).symm.covariance_eq_zero (hRawMem p) (hRawMem q), mul_zero]
            simp
          · simp
    _ = (outerWeightVariance r : ℝ) * (∑ k, d k * e k) * (∑ i, a i * b i) := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      calc
        (∑ k, ∑ i, (d k * a i) * (e k * b i) * (outerWeightVariance r : ℝ)) =
            ∑ k, ((d k * e k) * ∑ i, a i * b i) * (outerWeightVariance r : ℝ) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = (outerWeightVariance r : ℝ) * (∑ k, d k * e k) * (∑ i, a i * b i) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              ring
    _ = (outerWeightVariance r : ℝ) * (∑ k, d k * e k) *
        inner ℝ (outerWeightNormalProjection r V u) (outerWeightNormalProjection r V v) := by
          rw [hab_inner]

end

end MMNNTrain
