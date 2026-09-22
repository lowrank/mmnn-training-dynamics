import MMNNTrain.InitializationReferenceCosineAnchorColumnMeasurability

/-! Joint measurability of the finite exposed anchor Gram determinant. -/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite exposed anchor-column Gram determinant is jointly measurable in the common
environment and its anchor rows. -/
theorem measurable_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_det
    {n r M : ℕ} (S : Finset (Fin n)) (x y : ℝ) (s : Fin 5 → Fin n) :
    Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) p.1 S p.2 x y s).det) := by
  have hentry (i : Fin 5) (k : S) : Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
        (M := M) p.1 S p.2 x y s i k) :=
    measurable_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorEntry S x y s i k
  have hgram (i j : Fin 5) : Measurable (fun p :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) p.1 S p.2 x y s i j) := by
    simp only [frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram,
      frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix, Matrix.mul_apply,
      Matrix.transpose_apply]
    apply Finset.measurable_sum
    intro k _
    exact (hentry i k).mul (hentry j k)
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <| Finset.measurable_prod _ fun i _ ↦ hgram (sigma i) i

end

end MMNNTrain
