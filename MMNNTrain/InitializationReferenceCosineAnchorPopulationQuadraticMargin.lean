import MMNNTrain.FiniteFiveGramQuadraticMarginDeterminant
import MMNNTrain.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.InitializationReferenceCosineAnchorRemainderPopulationPSD

/-! Deterministic population margins inherited from the finite anchor Gram. -/

namespace MMNNTrain

noncomputable section

/-- The anchored conditional population matrix is positive semidefinite. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix_posSemidef
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
      (M := M) e S anchor x y s).PosSemidef := by
  rw [frozenHiddenTaylorConditionalReferenceCosineAnchorPopulation_eq_columnGram_add_remainder]
  exact (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_posSemidef
    (M := M) e S anchor x y s).add
      (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderPopulationMatrix_posSemidef
        (M := M) hn e he S anchor x y s)

/-- An anchor-Gram determinant and trace margin give the same quadratic lower margin to the
full conditional population. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorPopulation_quadratic_lower
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) {d traceCap : ℝ}
    (hdet : d ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det)
    (htrace : (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).trace ≤ traceCap) (htraceCap : 0 < traceCap)
    (a : Fin 5 → ℝ) :
    (d / traceCap ^ 4) * dotProduct a a ≤
      dotProduct a (Matrix.mulVec
        (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
          (M := M) e S anchor x y s) a) := by
  rw [frozenHiddenTaylorConditionalReferenceCosineAnchorPopulation_eq_columnGram_add_remainder,
    Matrix.add_mulVec, dotProduct_add]
  calc
    (d / traceCap ^ 4) * dotProduct a a ≤ dotProduct a (Matrix.mulVec
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) e S anchor x y s) a) :=
      Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
        (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e S anchor x y s)
        (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_posSemidef
          (M := M) e S anchor x y s) hdet htrace htraceCap a
    _ ≤ _ := le_add_of_nonneg_right
      ((frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderPopulationMatrix_posSemidef
        (M := M) hn e he S anchor x y s).dotProduct_mulVec_nonneg a)

/-- The same finite anchor data gives an explicit determinant floor for the population matrix. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorPopulation_det_lower
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) {d traceCap : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det)
    (htrace : (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).trace ≤ traceCap) (htraceCap : 0 < traceCap) :
    (d / traceCap ^ 4) ^ 5 ≤
      (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
        (M := M) e S anchor x y s).det := by
  apply finiteFiveGram_det_lower_of_quadratic_margin
    (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
      (M := M) e S anchor x y s)
    (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix_posSemidef
      (M := M) hn e he S anchor x y s)
  · exact div_nonneg hd (pow_nonneg htraceCap.le 4)
  · exact frozenHiddenTaylorConditionalReferenceCosineAnchorPopulation_quadratic_lower
      (M := M) hn e he S anchor x y s hdet htrace htraceCap

end

end MMNNTrain
