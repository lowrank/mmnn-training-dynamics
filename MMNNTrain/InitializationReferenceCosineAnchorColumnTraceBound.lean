import MMNNTrain.InitializationReferenceCosineAnchorColumnGram
import MMNNTrain.InitializationReferenceCosineAnchorRemainderBound

/-! Deterministic trace control for the exposed reference-cosine anchor Gram. -/

namespace MMNNTrain

noncomputable section

/-- On the common frequency event, every exposed anchor entry is at most `n⁻¹`. -/
theorem abs_frozenHiddenTaylorConditionalReferenceCosineAnchorEntry_le_inv
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i : Fin 5) (k : S) :
    |frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
      (M := M) e S anchor x y s i k| ≤ (n : ℝ)⁻¹ := by
  let rows := initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ (0, 0))
  have hrows : nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows) ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r :=
    (nonAmplitudeEnvironmentTuple_outerFeatureMatrixReassembly_mem_frequency_iff e rows).mpr he
  exact abs_referenceCosineFiveRowMinorMatrix_compactifiedChordSection_le_inv hn
    (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) x y s hrows i k

/-- Each anchor-Gram diagonal entry has the cardinality-sensitive `n⁻²` ceiling. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_diagonal_le
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s i i ≤ (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
  let C := frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
    (M := M) e S anchor x y s
  have hterm (k : S) : C i k * C i k ≤ ((n : ℝ)⁻¹) ^ 2 := by
    calc
      C i k * C i k = |C i k| ^ 2 := by rw [sq_abs]; ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          simpa only [C, frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix] using
            abs_frozenHiddenTaylorConditionalReferenceCosineAnchorEntry_le_inv
              (M := M) hn e he S anchor x y s i k) 2
  change (∑ k, C i k * C i k) ≤ (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2
  calc
    ∑ k, C i k * C i k ≤ ∑ _ : S, ((n : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by simp

/-- The exposed anchor Gram has a deterministic trace ceiling on the common frequency event. -/
theorem trace_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_le
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) :
    Matrix.trace (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s) ≤ 5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
  let G := frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
    (M := M) e S anchor x y s
  have hdiagonal (i : Fin 5) : G i i ≤ (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
    exact frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_diagonal_le
      (M := M) hn e he S anchor x y s i
  change (∑ i : Fin 5, G i i) ≤ 5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2
  calc
    ∑ i : Fin 5, G i i ≤ ∑ _ : Fin 5, (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hdiagonal i
    _ = 5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      ring

end

end MMNNTrain
