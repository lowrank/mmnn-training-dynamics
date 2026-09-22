import MMNNTrain.InitializationReferenceCosineAnchorPopulationTailTransport

/-! Identification of the transported anchored event with the literal raw minor. -/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Reassembling the actual anchor and complementary rows gives the literal
selected reference-cosine Gram at the initialization sample. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_rows_eq_minor
    {n r M : ℕ} (S : Finset (Fin n)) (z : InitializationCoordinate n r → ℝ)
    (x y : ℝ) (s : Fin 5 → Fin n) :
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
        (initializationOuterFeatureAnchorRows n r S z)
        (initializationOuterFeatureRemainderRows n r S z) x y s =
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z)) s := by
  unfold frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
  have hnonamplitude := congrArg (nonAmplitudeEnvironmentTuple n r)
    (outerFeatureMatrixReassembly_anchorRemainder_rows_eq S z)
  exact congrArg (fun e : NonAmplitudeEnvironment n r ↦
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) hnonamplitude

/-- The reassembled determinant-failure event is the literal raw selected-minor
determinant-failure event. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_rows_det_lt_iff
    {n r M : ℕ} (S : Finset (Fin n)) (z : InitializationCoordinate n r → ℝ)
    (x y d : ℝ) (s : Fin 5 → Fin n) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
      (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
      (initializationOuterFeatureAnchorRows n r S z)
      (initializationOuterFeatureRemainderRows n r S z) x y s).det < d ↔
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z)) s).det < d := by
  rw [frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_rows_eq_minor
    (M := M) S z x y s]

/-- Any tail bound for the reassembled anchored Gram is exactly a tail bound
for the literal raw selected reference-cosine minor. -/
theorem measure_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det_lt_le_of_anchor
    {n r M : ℕ} (S : Finset (Fin n)) (x y d : ℝ) (s : Fin 5 → Fin n)
    {c : ℝ≥0∞}
    (htail : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
        (initializationOuterFeatureAnchorRows n r S z)
        (initializationOuterFeatureRemainderRows n r S z) x y s).det < d} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z)) s).det < d} ≤ c := by
  have hevent :
      {z | (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z)) s).det < d} =
      {z | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
        (initializationOuterFeatureAnchorRows n r S z)
        (initializationOuterFeatureRemainderRows n r S z) x y s).det < d} := by
    ext z
    exact (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_rows_det_lt_iff
      (M := M) S z x y d s).symm
  rw [hevent]
  exact htail

end

end MMNNTrain
