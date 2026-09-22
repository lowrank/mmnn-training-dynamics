import MMNNTrain.InitializationReferenceCosineAnchorMatrix

/-! Compactified-section locality for the literal selected reference-cosine minor. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

theorem frozenHiddenTaylorCompactifiedSineSectionL2_reassembly_eq_of_eq_at
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (x y : ℝ) (k : Fin n)
    (hrow : rows k = rows' k) :
    frozenHiddenTaylorConditionalSineSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))) k =
      frozenHiddenTaylorConditionalSineSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))) k := by
  let E := nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)
  let E' := nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')
  have hsection : nonAmplitudeEnvironmentCompactifiedChordSection n r x y E =
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y E' :=
    nonAmplitudeEnvironmentCompactifiedChordSection_outerFeatureMatrixReassembly_eq e rows rows' x y
  change frozenHiddenTaylorConditionalSineSectionL2 n r M E
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y E)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y E) k = _
  cases hsection
  exact frozenHiddenTaylorSineSectionL2_outerFeatureMatrixReassembly_eq_of_eq_at
    (M := M) e rows rows'
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y E)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y E) k hrow

theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactified_reassembly_eq
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i : Fin 5) (k : Fin n)
    (hcos : rows (s i) = rows' (s i)) (hsine : rows k = rows' k) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M)
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))) s i k =
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M)
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows'))) s i k := by
  let E := nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)
  let E' := nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows')
  have hsection : nonAmplitudeEnvironmentCompactifiedChordSection n r x y E =
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y E' :=
    nonAmplitudeEnvironmentCompactifiedChordSection_outerFeatureMatrixReassembly_eq e rows rows' x y
  change frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) E
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y E)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y E) s i k = _
  cases hsection
  exact frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_reassembly_eq_of_eq_at
    (M := M) e rows rows'
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y E)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y E) s i k hcos hsine

end

end MMNNTrain
