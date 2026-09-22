import MMNNTrain.InitializationReferenceCosineAnchorGram

/-! One-row factorization of complementary compactified minor entries. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A complementary selected-minor entry evaluated with all complementary rows
replaced by one prescribed row. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i : Fin 5) (k : (Finset.univ \ S : Finset (Fin n)))
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
    (n := n) (r := r) (M := M)
    (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
      (initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ p))))
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
        (initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ p)))))
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
        (initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ p))))) s i k

/-- Once all selected cosine rows are anchors, a complementary literal minor
entry depends only on its one complementary phase/weight row. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_assemble_eq_anchorRemainder
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) (i : Fin 5)
    (k : (Finset.univ \ S : Finset (Fin n))) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M)
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
          (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder)))
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
            (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder))))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
            (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder)))) s i k =
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
        (M := M) e S anchor x y s i k (remainder k) := by
  let rows := initializationOuterFeatureAnchorRemainderAssemble S anchor remainder
  let rows' := initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ remainder k)
  have hcos : rows (s i) = rows' (s i) := by
    dsimp only [rows, rows']
    rw [initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem S anchor remainder
      (s i) (hanchor i),
      initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem S anchor (fun _ ↦ remainder k)
        (s i) (hanchor i)]
  have hnot : (k : Fin n) ∉ S := (Finset.mem_sdiff.mp k.2).2
  have hsine : rows k = rows' k := by
    dsimp only [rows, rows']
    rw [initializationOuterFeatureAnchorRemainderAssemble_apply_of_not_mem S anchor remainder
      k hnot,
      initializationOuterFeatureAnchorRemainderAssemble_apply_of_not_mem S anchor
        (fun _ ↦ remainder k) k hnot]
  simpa only [rows, rows', frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry] using
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactified_reassembly_eq
      (M := M) e rows rows' x y s i k hcos hsine

end

end MMNNTrain
