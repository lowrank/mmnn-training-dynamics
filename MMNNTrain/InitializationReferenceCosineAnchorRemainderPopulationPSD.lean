import MMNNTrain.InitializationReferenceCosineAnchorRemainderIntegrable
/-! Positive semidefiniteness of the complementary conditional population. -/
namespace MMNNTrain
open MeasureTheory ProbabilityTheory
noncomputable section
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderPopulationMatrix_posSemidef
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderPopulationMatrix
      (M := M) e S anchor x y s).PosSemidef := by
  let μ := frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S
  have hint (k : (Finset.univ \ S : Finset (Fin n))) (i j : Fin 5) :
      Integrable (fun rows ↦
        frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
          (M := M) e S anchor x y s i j k (rows k)) μ := by
    simpa only [μ] using
      integrable_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) hn e he S anchor x y s i j k
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    unfold frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderPopulationMatrix
    apply Finset.sum_congr rfl
    intro k _
    apply integral_congr_ae
    filter_upwards with rows
    simp only [frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct]
    ring
  · intro a
    change 0 ≤ ∑ i, a i * ∑ j, (∑ k, μ[fun rows ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j k (rows k)]) * a j
    calc
      0 ≤ ∑ k, ∫ rows, (∑ i, a i *
          frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
            (M := M) e S anchor x y s i k (rows k)) ^ 2 ∂μ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      _ = ∑ k, ∑ i, ∑ j, ∫ rows,
          a i * frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
            (M := M) e S anchor x y s i j k (rows k) * a j ∂μ := by
        apply Finset.sum_congr rfl
        intro k _
        calc
          (∫ rows, (∑ i, a i *
              frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
                (M := M) e S anchor x y s i k (rows k)) ^ 2 ∂μ) =
              ∫ rows, ∑ i, ∑ j,
                a i * frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
                  (M := M) e S anchor x y s i j k (rows k) * a j ∂μ := by
                apply integral_congr_ae
                filter_upwards with rows
                rw [pow_two, Finset.sum_mul]
                simp_rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                apply Finset.sum_congr rfl
                intro j _
                simp only [frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct]
                ring
          _ = ∑ i, ∑ j, ∫ rows,
              a i * frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
                (M := M) e S anchor x y s i j k (rows k) * a j ∂μ := by
                rw [integral_finsetSum Finset.univ fun i _ ↦
                  integrable_finsetSum Finset.univ fun j _ ↦
                    ((hint k i j).const_mul (a i)).mul_const (a j)]
                apply Finset.sum_congr rfl
                intro i _
                rw [integral_finsetSum Finset.univ fun j _ ↦
                  ((hint k i j).const_mul (a i)).mul_const (a j)]
      _ = ∑ i, a i * ∑ j, (∑ k, μ[fun rows ↦
          frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
            (M := M) e S anchor x y s i j k (rows k)]) * a j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        symm
        calc
          a i * ((∑ k, μ[fun rows ↦
              frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
                (M := M) e S anchor x y s i j k (rows k)]) * a j) =
              (a i * ∑ k, μ[fun rows ↦
                frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
                  (M := M) e S anchor x y s i j k (rows k)]) * a j := by ring
          _ = ∑ k, ∫ rows,
              a i * frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
                (M := M) e S anchor x y s i j k (rows k) * a j ∂μ := by
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro k _
                rw [← integral_const_mul, ← integral_mul_const]
end
end MMNNTrain
