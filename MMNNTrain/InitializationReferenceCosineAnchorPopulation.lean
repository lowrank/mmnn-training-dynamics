import MMNNTrain.InitializationReferenceCosineAnchorRemainderHoeffding

/-! Anchor-column contribution and population center for the literal minor Gram. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A selected anchor-column entry evaluated with zero complementary rows. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i : Fin 5) (k : S) : ℝ :=
  frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
    (n := n) (r := r) (M := M)
    (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
      (initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ (0, 0)))))
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
        (initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ (0, 0))))))
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
        (initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ (0, 0)))))) s i k

/-- The anchored conditional population Gram: exact anchor columns plus the
independent complementary-row expectations. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦
    (∑ k : S, frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
      (M := M) e S anchor x y s i k *
      frozenHiddenTaylorConditionalReferenceCosineAnchorEntry (M := M) e S anchor x y s j k) +
    ∑ k : (Finset.univ \ S : Finset (Fin n)),
      (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S)[fun rows ↦
        frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
          (M := M) e S anchor x y s i j k (rows k)]

/-- An anchor-column entry is independent of the complementary row array. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_assemble_eq_anchorEntry
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) (i : Fin 5) (k : S) :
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
      frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
        (M := M) e S anchor x y s i k := by
  let rows := initializationOuterFeatureAnchorRemainderAssemble S anchor remainder
  let rows' := initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ (0, 0))
  have hcos : rows (s i) = rows' (s i) := by
    dsimp only [rows, rows']
    rw [initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem S anchor remainder
      (s i) (hanchor i),
      initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem S anchor (fun _ ↦ (0, 0))
        (s i) (hanchor i)]
  have hsine : rows k = rows' k := by
    dsimp only [rows, rows']
    rw [initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem S anchor remainder k k.2,
      initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem S anchor (fun _ ↦ (0, 0))
        k k.2]
  simpa only [rows, rows', frozenHiddenTaylorConditionalReferenceCosineAnchorEntry] using
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactified_reassembly_eq
      (M := M) e rows rows' x y s i k hcos hsine

end

end MMNNTrain
