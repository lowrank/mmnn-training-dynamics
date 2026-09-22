import MMNNTrain.InitializationReferenceCosineAnchorColumnGram
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMeasurability

/-! Joint measurability of the literal exposed anchor columns. -/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- An exposed reference-cosine anchor entry is jointly measurable in the common environment
and the finite anchor array. -/
theorem measurable_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
    {n r M : ℕ} (S : Finset (Fin n)) (x y : ℝ) (s : Fin 5 → Fin n)
    (i : Fin 5) (k : S) :
    Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
        (M := M) p.1 S p.2 x y s i k) := by
  let zrows : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ) := fun _ ↦ (0, 0)
  have hzrows : Measurable (fun _ :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦ zrows) :=
    measurable_const
  have hrows : Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦
      initializationOuterFeatureAnchorRemainderAssemble S p.2 zrows) :=
    (measurable_uncurry_initializationOuterFeatureAnchorRemainderAssemble S).comp
      (measurable_snd.prodMk hzrows)
  have hreassembly : Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦
      outerFeatureMatrixReassembly n r p.1
        (initializationOuterFeatureAnchorRemainderAssemble S p.2 zrows)) :=
    (measurable_outerFeatureMatrixReassembly n r).comp (measurable_fst.prodMk hrows)
  have htuple : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun c ↦ measurable_pi_apply (c : InitializationCoordinate n r)
  have hnonamplitude := htuple.comp hreassembly
  simpa only [frozenHiddenTaylorConditionalReferenceCosineAnchorEntry, zrows,
    Function.comp_def] using
    (measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactified_apply
      (M := M) x y s i k).comp hnonamplitude

end

end MMNNTrain
