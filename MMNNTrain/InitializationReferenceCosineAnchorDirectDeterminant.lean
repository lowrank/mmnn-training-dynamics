import MMNNTrain.FiniteFiveGramQuadraticMarginDeterminant
import MMNNTrain.FiniteGramColumnRestriction
import
  MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorQuantitativeMargin
import MMNNTrain.InitializationReferenceCosineAnchorDirectMinor

/-! The exposed anchor determinant directly lower-bounds the literal minor. -/

namespace MMNNTrain

noncomputable section

/-- An anchor determinant and trace margin directly lower-bound the literal
minor's quadratic form. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_quadratic_lower
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) {d traceCap : ℝ}
    (hdet : d ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det)
    (htrace : (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).trace ≤ traceCap) (htraceCap : 0 < traceCap)
    (a : Fin 5 → ℝ) :
    (d / traceCap ^ 4) * dotProduct a a ≤ dotProduct a (Matrix.mulVec
      (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) e S anchor remainder x y s) a) := by
  let B := frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMatrix
    (M := M) e S anchor remainder x y s
  have hcolumns := frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix_eq_columnRestrict
    (M := M) e S anchor remainder x y s hanchor
  calc
    (d / traceCap ^ 4) * dotProduct a a ≤ dotProduct a (Matrix.mulVec
        (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e S anchor x y s) a) :=
      Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
        _ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_posSemidef
          (M := M) e S anchor x y s) hdet htrace htraceCap a
    _ = dotProduct a (Matrix.mulVec (Matrix.columnRestrict B S *
        (Matrix.columnRestrict B S).transpose) a) := by
      simp only [B, ← hcolumns, frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram]
    _ ≤ dotProduct a (Matrix.mulVec (B * B.transpose) a) :=
      Matrix.dotProduct_columnRestriction_gram_le B S a
    _ = dotProduct a (Matrix.mulVec
        (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
          (M := M) e S anchor remainder x y s) a) := by rfl

/-- The exposed anchor determinant alone gives a deterministic literal-minor determinant floor. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det_lower
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) {d traceCap : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det)
    (htrace : (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).trace ≤ traceCap) (htraceCap : 0 < traceCap) :
    (d / traceCap ^ 4) ^ 5 ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
      (M := M) e S anchor remainder x y s).det := by
  apply finiteFiveGram_det_lower_of_quadratic_margin _
    (by
      unfold frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
      exact frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_posSemidef _ _ _ _)
  · exact div_nonneg hd (pow_nonneg htraceCap.le _)
  · exact frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_quadratic_lower
      (M := M) e S anchor remainder x y s hanchor hdet htrace htraceCap

end

end MMNNTrain
