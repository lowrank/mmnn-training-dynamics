import MMNNTrain.InitializationReferenceCosineAnchorPopulation

/-! Exact identification of the centered product sum with the literal Gram deviation. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The actual literal five-row Gram after anchoring and reassembling rows. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) : Matrix (Fin 5) (Fin 5) ℝ :=
  frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
    (n := n) (r := r) (M := M)
    (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
      (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder)))
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
        (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder))))
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
        (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder)))) s

/-- The literal anchored Gram minus its conditional population matrix is
exactly the centered complementary product sum. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_apply_sub_population_eq
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) (i j : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) e S anchor remainder x y s i j -
      frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
        (M := M) e S anchor x y s i j =
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredDeviation
        (M := M) e S anchor x y s i j remainder := by
  classical
  unfold frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
  rw [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_apply_eq_sum]
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  unfold frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredDeviation
  rw [Finset.sum_subtype S (fun _ ↦ Iff.rfl)]
  rw [Finset.sum_subtype (Finset.univ \ S) (fun _ ↦ Iff.rfl)]
  simp_rw [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_assemble_eq_anchorEntry
    (M := M) e S anchor remainder x y s hanchor i,
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_assemble_eq_anchorEntry
      (M := M) e S anchor remainder x y s hanchor j,
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_assemble_eq_anchorRemainder
      (M := M) e S anchor remainder x y s hanchor i,
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_assemble_eq_anchorRemainder
      (M := M) e S anchor remainder x y s hanchor j]
  simp only [frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct]
  let f : (Finset.univ \ S : Finset (Fin n)) → ℝ := fun k ↦
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
      (M := M) e S anchor x y s i k (remainder k) *
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
      (M := M) e S anchor x y s j k (remainder k)
  let g : (Finset.univ \ S : Finset (Fin n)) → ℝ := fun k ↦
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S)[fun rows ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
        (M := M) e S anchor x y s i k (rows k) *
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
        (M := M) e S anchor x y s j k (rows k)]
  change (∑ k, f k) + (∑ k : S,
      frozenHiddenTaylorConditionalReferenceCosineAnchorEntry (M := M) e S anchor x y s i k *
        frozenHiddenTaylorConditionalReferenceCosineAnchorEntry (M := M) e S anchor x y s j k) -
      ((∑ k : S,
        frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
          (M := M) e S anchor x y s i k *
        frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
          (M := M) e S anchor x y s j k) + (∑ k, g k)) = ∑ k, (f k - g k)
  calc
    _ = (∑ k, f k) - ∑ k, g k := by ring
    _ = ∑ k, (f k - g k) := (Finset.sum_sub_distrib f g).symm

end

end MMNNTrain
