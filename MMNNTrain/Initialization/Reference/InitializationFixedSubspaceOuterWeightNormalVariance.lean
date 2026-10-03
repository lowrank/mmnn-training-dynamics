import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceOuterWeightNormalGaussian

/-!
Exact scalar variance bookkeeping for the fixed-subspace outer-row normal
surrogate.  The subspace and coefficients are deterministic here; this gives
no conditional law after a trajectory-dependent projection.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The scalar normal surrogate has the product variance of its row
coefficients and its projected test vector. -/
theorem initializationOuterWeightNormalScalarSurrogate_variance {n r : ℕ}
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (d : Fin n → ℝ)
    (u : OuterWeightRowEuclideanSpace r) :
    Var[initializationOuterWeightNormalScalarSurrogate V d u;
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))] =
      (outerWeightVariance r : ℝ) * (∑ k, d k ^ 2) *
        ‖outerWeightNormalProjection r V u‖ ^ 2 := by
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
      (fun p => measurable_const_mul (d p.1 * a p.2))
  have hmem (p : Fin n × Fin r) : MemLp
      (fun z : InitializationCoordinate n r → ℝ =>
        (d p.1 * a p.2) * z (.outerWeight p.1 p.2)) 2 μ :=
    (initialization_outerWeight_hasSubgaussianMGF n r p.1 p.2).memLp 2 |>.const_mul _
  have hpair : Set.Pairwise
      (↑(Finset.univ : Finset (Fin n × Fin r)) : Set (Fin n × Fin r))
      (fun p q => (fun z : InitializationCoordinate n r → ℝ =>
        (d p.1 * a p.2) * z (.outerWeight p.1 p.2)) ⟂ᵢ[μ]
        (fun z : InitializationCoordinate n r → ℝ =>
          (d q.1 * a q.2) * z (.outerWeight q.1 q.2))) := by
    intro p hp q hq hpq
    exact hScaled.indepFun hpq
  have ha_norm : ∑ i, a i ^ 2 = ‖outerWeightNormalProjection r V u‖ ^ 2 := by
    dsimp [a]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.inner_apply]
    ring
  change Var[(fun z : InitializationCoordinate n r → ℝ => ∑ k, ∑ i,
    (d k * a i) * z (.outerWeight k i)); μ] = _
  calc
    Var[(fun z : InitializationCoordinate n r → ℝ => ∑ k, ∑ i,
        (d k * a i) * z (.outerWeight k i)); μ] =
        Var[∑ p : Fin n × Fin r, (fun z : InitializationCoordinate n r → ℝ =>
          (d p.1 * a p.2) * z (.outerWeight p.1 p.2)); μ] := by
          congr 1
          funext z
          rw [← Finset.univ_product_univ, Finset.sum_product]
          simp only [Finset.sum_apply]
    _ = ∑ p : Fin n × Fin r, Var[(fun z : InitializationCoordinate n r → ℝ =>
        (d p.1 * a p.2) * z (.outerWeight p.1 p.2)); μ] :=
      IndepFun.variance_sum (s := Finset.univ) (fun p _ => hmem p) hpair
    _ = ∑ p : Fin n × Fin r, (d p.1 * a p.2) ^ 2 * (outerWeightVariance r : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [variance_const_mul, initialization_outerWeight_variance]
    _ = (outerWeightVariance r : ℝ) * (∑ k, d k ^ 2) * (∑ i, a i ^ 2) := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      calc
        (∑ k, ∑ i, (d k * a i) ^ 2 * (outerWeightVariance r : ℝ)) =
            ∑ k, (d k ^ 2 * ∑ i, a i ^ 2) * (outerWeightVariance r : ℝ) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = (outerWeightVariance r : ℝ) * (∑ k, d k ^ 2) * (∑ i, a i ^ 2) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              ring
    _ = (outerWeightVariance r : ℝ) * (∑ k, d k ^ 2) *
        ‖outerWeightNormalProjection r V u‖ ^ 2 := by rw [ha_norm]

end

end MMNNTrain
