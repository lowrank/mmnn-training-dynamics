import MMNNTrain.FiniteGramColumnRestriction
import MMNNTrain.InitializationReferenceCosineAnchorColumnGram
import MMNNTrain.InitializationReferenceCosineAnchorPopulationBridge

/-! The literal matrix behind an anchored reference-cosine minor. -/

namespace MMNNTrain

noncomputable section

/-- The selected minor matrix after the anchor and complementary rows are reassembled. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMatrix
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) : Matrix (Fin 5) (Fin n) ℝ :=
  frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
    (n := n) (r := r) (M := M)
    (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
      (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder)))
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
        (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder))))
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
        (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder)))) s

/-- The exposed anchor columns are exactly the matching columns of the reassembled minor. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix_eq_columnRestrict
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) :
    frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
        (M := M) e S anchor x y s =
      Matrix.columnRestrict
        (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMatrix
          (M := M) e S anchor remainder x y s) S := by
  ext i k
  exact (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_assemble_eq_anchorEntry
    (M := M) e S anchor remainder x y s hanchor i k).symm

end

end MMNNTrain
