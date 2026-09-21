import MMNNTrain.InitializationReferenceCosineAnchorPopulationBridge
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMeasurability

/-! Joint measurability for the anchored reference-cosine Gram and its determinant event. -/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The anchored Gram determinant is measurable jointly in the common
environment, the selected anchor rows, and the complementary rows. -/
theorem measurable_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det
    {n r M : ℕ} (S : Finset (Fin n)) (x y : ℝ) (s : Fin 5 → Fin n) :
    Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (S → ℝ × (Fin r → ℝ))) ×
        ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) ↦
      (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) p.1.1 S p.1.2 p.2 x y s).det) := by
  have hrows : Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (S → ℝ × (Fin r → ℝ))) ×
        ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) ↦
      initializationOuterFeatureAnchorRemainderAssemble S p.1.2 p.2) :=
    (measurable_uncurry_initializationOuterFeatureAnchorRemainderAssemble S).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hreassembly : Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (S → ℝ × (Fin r → ℝ))) ×
        ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixReassembly n r p.1.1
        (initializationOuterFeatureAnchorRemainderAssemble S p.1.2 p.2)) :=
    (measurable_outerFeatureMatrixReassembly n r).comp
      ((measurable_fst.comp measurable_fst).prodMk hrows)
  have hnonamplitudeTuple : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun c ↦ measurable_pi_apply (c : InitializationCoordinate n r)
  have hnonamplitude : Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (S → ℝ × (Fin r → ℝ))) ×
        ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) ↦
      nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r p.1.1
          (initializationOuterFeatureAnchorRemainderAssemble S p.1.2 p.2))) :=
    hnonamplitudeTuple.comp hreassembly
  change Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (S → ℝ × (Fin r → ℝ))) ×
        ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) ↦
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M)
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r p.1.1
            (initializationOuterFeatureAnchorRemainderAssemble S p.1.2 p.2)))
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r p.1.1
              (initializationOuterFeatureAnchorRemainderAssemble S p.1.2 p.2))))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r p.1.1
              (initializationOuterFeatureAnchorRemainderAssemble S p.1.2 p.2)))) s).det)
  set_option maxRecDepth 4096 in
    exact (measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_compactified_det
      (M := M) x y s).comp hnonamplitude

/-- The literal reassembled anchored determinant-failure event. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGramDetBadEvent
    {n r M : ℕ} (S : Finset (Fin n)) (x y d : ℝ) (s : Fin 5 → Fin n) :
    Set ((((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ×
      (S → ℝ × (Fin r → ℝ))) ×
      ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ))) :=
  {p | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
    (M := M) p.1.1 S p.1.2 p.2 x y s).det < d}

/-- The literal reassembled anchored determinant-failure event is measurable. -/
theorem measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGramDetBadEvent
    {n r M : ℕ} (S : Finset (Fin n)) (x y d : ℝ) (s : Fin 5 → Fin n) :
    MeasurableSet (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGramDetBadEvent
      (n := n) (r := r) (M := M) S x y d s) := by
  exact measurableSet_lt
    (measurable_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det
      (M := M) S x y s) measurable_const

end

end MMNNTrain

-- AUTO_AXIOM_CHECK_MARKER_DO_NOT_COMMIT
#print axioms MMNNTrain.measurable_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det
#print axioms MMNNTrain.frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGramDetBadEvent
#print axioms MMNNTrain.measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGramDetBadEvent
