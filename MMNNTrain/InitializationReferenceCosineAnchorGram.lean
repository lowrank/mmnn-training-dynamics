import MMNNTrain.InitializationReferenceCosineAnchorFiber

/-! Deterministic anchor/remainder decomposition of a literal minor Gram entry. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The five selected cosine-row indices used as anchors. -/
def frozenHiddenTaylorConditionalReferenceCosineFiveRowAnchorSet
    {n : ℕ} (s : Fin 5 → Fin n) : Finset (Fin n) :=
  Finset.univ.image s

theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowAnchorSet_mem
    {n : ℕ} (s : Fin 5 → Fin n) (i : Fin 5) :
    s i ∈ frozenHiddenTaylorConditionalReferenceCosineFiveRowAnchorSet s := by
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_apply_eq_sum
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) (i j : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e v hv s i j =
      ∑ k, frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
          (n := n) (r := r) (M := M) e v hv s i k *
        frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
          (n := n) (r := r) (M := M) e v hv s j k := by
  simp only [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram,
    Matrix.mul_apply, Matrix.transpose_apply]

/-- A literal five-row Gram entry is the sum of its selected-anchor and
independent complementary-column contributions. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_apply_eq_anchor_add_remainder
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) (i j : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e v hv s i j =
      (∑ k ∈ frozenHiddenTaylorConditionalReferenceCosineFiveRowAnchorSet s,
        frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
          (n := n) (r := r) (M := M) e v hv s i k *
        frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
          (n := n) (r := r) (M := M) e v hv s j k) +
      ∑ k ∈ (Finset.univ \ frozenHiddenTaylorConditionalReferenceCosineFiveRowAnchorSet s :
        Finset (Fin n)),
        frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
          (n := n) (r := r) (M := M) e v hv s i k *
        frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
          (n := n) (r := r) (M := M) e v hv s j k := by
  rw [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_apply_eq_sum]
  rw [← Finset.sum_sdiff (Finset.subset_univ _)]
  ring

end

end MMNNTrain
