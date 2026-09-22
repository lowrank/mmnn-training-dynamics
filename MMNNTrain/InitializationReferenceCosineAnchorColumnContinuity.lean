import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorContinuity
import MMNNTrain.InitializationOuterFeatureMatrixAnchorContinuity
import MMNNTrain.InitializationReferenceCosineAnchorColumnGram

/-!
Continuity of the literal finite anchor-column determinant.
-/

namespace MMNNTrain

noncomputable section

/-- Each zero-complement anchor entry is continuous in the exposed common
environment and anchor rows. -/
theorem continuous_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
    {n r M : ℕ} (S : Finset (Fin n)) (x y : ℝ) (s : Fin 5 → Fin n)
    (i : Fin 5) (k : S) :
    Continuous (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
        (M := M) p.1 S p.2 x y s i k) := by
  let f : (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) →
      NonAmplitudeEnvironment n r := fun p ↦
    nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r p.1
      (initializationOuterFeatureAnchorRemainderAssemble S p.2 (fun _ ↦ (0, 0))))
  have hf : Continuous f := by
    exact (continuous_nonAmplitudeEnvironmentTuple n r).comp
      (continuous_outerFeatureMatrixAnchorZeroReassembly (n := n) (r := r) S)
  have hmatrix := continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
    (n := n) (r := r) (M := M) x y s
  have hentry : Continuous (fun e : NonAmplitudeEnvironment n r ↦
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s i (k : Fin n)) :=
    (continuous_apply (k : Fin n)).comp ((continuous_apply i).comp hmatrix)
  refine (hentry.comp hf).congr ?_
  intro p
  rfl

/-- The literal anchor-column Gram determinant is continuous in the finite
common environment and anchor block. -/
theorem continuous_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_det
    {n r M : ℕ} (S : Finset (Fin n)) (x y : ℝ) (s : Fin 5 → Fin n) :
    Continuous (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) p.1 S p.2 x y s).det) := by
  have hmatrix : Continuous (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
        (M := M) p.1 S p.2 x y s) := by
    exact continuous_matrix fun i k ↦
      continuous_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorEntry S x y s i k
  exact (hmatrix.matrix_mul hmatrix.matrix_transpose).matrix_det

end

end MMNNTrain
