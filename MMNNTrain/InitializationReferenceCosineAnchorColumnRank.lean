import MMNNTrain.FiniteMatrixGramSelector
import MMNNTrain.InitializationReferenceCosineAnchorColumnGram

/-!
The finite-rank criterion for positivity of the literal anchor Gram.
-/

namespace MMNNTrain

noncomputable section

/-- Linear independence of the five exposed anchor rows gives the strictly
positive determinant needed by the anchor-margin witness. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_det_pos_of_rows_independent
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n)
    (hli : LinearIndependent ℝ
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
        (M := M) e S anchor x y s).transpose.col) :
    0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det := by
  let C := frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
    (M := M) e S anchor x y s
  have hliC : LinearIndependent ℝ C.row := by
    simpa only [C, Matrix.row, Matrix.col, Matrix.transpose_transpose] using hli
  have hvec : Function.Injective C.vecMul := Matrix.vecMul_injective_iff.mpr hliC
  have hpos : (C * C.transpose).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self C hvec
  simpa only [C, frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram] using hpos.det_pos

end

end MMNNTrain
