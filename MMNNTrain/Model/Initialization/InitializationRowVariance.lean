import MMNNTrain.Initialization.ProbabilityBounds.InitializationLinearTails

/-!
Exact second-moment bookkeeping for deterministic linear combinations of one
initialized outer-weight row.  This is separate from the sub-Gaussian tail
bound: the result below is an equality of variances.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- A deterministic weighted sum of one initialized outer-weight row has
variance equal to the common coordinate variance times the sum of squared
weights. -/
theorem initialization_outerWeight_row_weighted_variance
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ) :
    Var[(fun z : InitializationCoordinate n r → ℝ =>
      ∑ i, a i * z (.outerWeight k i));
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))] =
      (outerWeightVariance r : ℝ) * ∑ i, a i ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hRaw : iIndepFun (fun i (z : InitializationCoordinate n r → ℝ) =>
      z (.outerWeight k i)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro i j hij
    injection hij
  have hScaled : iIndepFun (fun i (z : InitializationCoordinate n r → ℝ) =>
      a i * z (.outerWeight k i)) μ := by
    change iIndepFun (fun i => (fun x => a i * x) ∘
      fun z : InitializationCoordinate n r → ℝ => z (.outerWeight k i)) μ
    exact hRaw.comp (fun i x => a i * x) (fun i => measurable_const_mul (a i))
  have hmem (i : Fin r) : MemLp
      (fun z : InitializationCoordinate n r → ℝ => a i * z (.outerWeight k i)) 2 μ :=
    (initialization_outerWeight_hasSubgaussianMGF n r k i).memLp 2 |>.const_mul (a i)
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin r)))
      (fun i j => (fun z : InitializationCoordinate n r → ℝ =>
        a i * z (.outerWeight k i)) ⟂ᵢ[μ]
        (fun z : InitializationCoordinate n r → ℝ =>
          a j * z (.outerWeight k j))) := by
    intro i hi j hj hij
    exact hScaled.indepFun hij
  change Var[(fun z : InitializationCoordinate n r → ℝ =>
    ∑ i, a i * z (.outerWeight k i)); μ] = _
  calc
    Var[(fun z : InitializationCoordinate n r → ℝ =>
        ∑ i, a i * z (.outerWeight k i)); μ] =
        Var[∑ i, (fun z : InitializationCoordinate n r → ℝ =>
          a i * z (.outerWeight k i)); μ] := by
          congr 1
          funext z
          simp only [Finset.sum_apply]
    _ = ∑ i, Var[(fun z : InitializationCoordinate n r → ℝ =>
        a i * z (.outerWeight k i)); μ] :=
      IndepFun.variance_sum (s := Finset.univ) (fun i _ => hmem i) hpair
    _ = ∑ i, a i ^ 2 * (outerWeightVariance r : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [variance_const_mul, initialization_outerWeight_variance]
    _ = (outerWeightVariance r : ℝ) * ∑ i, a i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

end

end MMNNTrain
