import MMNNTrain.InitializationFrozenHiddenTaylorChordSineL2Continuity
import MMNNTrain.InitializationFrozenHiddenTaylorCosineL2Continuity
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinor

/-!
Continuity of the literal compactified reference-cosine selected minor and
its row-Gram determinant in the non-amplitude environment.
-/

namespace MMNNTrain

noncomputable section

private theorem continuous_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_apply
    {n r M : ℕ} (x y : ℝ) (i k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) i k) := by
  unfold frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
  exact ((continuous_const.mul continuous_const).mul continuous_const).mul
    ((continuous_frozenHiddenTaylorConditionalCosineFeatureL2 (n := n) (r := r) (M := M) i).inner
      (continuous_frozenHiddenTaylorConditionalChordSineSectionL2
        (n := n) (r := r) (M := M) x y k))

/-- The literal compactified all-cosine analysis matrix is continuous in the
complete non-amplitude environment. -/
theorem continuous_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
    {n r M : ℕ} (x y : ℝ) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)) :=
  continuous_matrix fun i k ↦
    continuous_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_apply x y i k

/-- Every entry of a fixed selected compactified reference-cosine minor is
continuous in the complete non-amplitude environment. -/
theorem continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
    {n r M : ℕ} (x y : ℝ) (s : Fin 5 → Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) := by
  simpa only [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix,
    Matrix.submatrix_apply, id_eq] using
    (continuous_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
      (n := n) (r := r) (M := M) x y).matrix_submatrix s id

/-- The determinant of the literal selected compactified row Gram is
continuous in the complete non-amplitude environment. -/
theorem continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det
    {n r M : ℕ} (x y : ℝ) (s : Fin 5 → Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
  exact (continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
    (n := n) (r := r) (M := M) x y s |>.matrix_mul
      (continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M) x y s).matrix_transpose).matrix_det

end

end MMNNTrain
