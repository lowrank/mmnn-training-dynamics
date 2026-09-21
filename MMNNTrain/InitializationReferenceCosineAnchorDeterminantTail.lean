import MMNNTrain.InitializationReferenceCosineAnchorColumnTraceBound
import MMNNTrain.InitializationReferenceCosineAnchorPopulationQuadraticMargin
import MMNNTrain.InitializationReferenceCosineAnchorPopulationQuadraticTail

/-! The literal anchor determinant is the only margin input left in the conditional tail. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- An exposed anchor-Gram determinant floor gives a fully explicit conditional Hoeffding tail
for the literal reassembled minor Gram. -/
theorem measureReal_anchorRemainderGram_det_lt_le_of_anchor_det_lower
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) {a epsilon d : ℝ}
    (hanchorDet : a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det)
    (hmargin : 0 ≤ a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4 - 5 * epsilon)
    (hepsilon : 0 ≤ epsilon)
    (hdet : d ≤ (a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4 - 5 * epsilon) ^ 5) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S).real
      {remainder | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) e S anchor remainder x y s).det < d} ≤
      50 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : (Finset.univ \ S : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-((n : ℝ)⁻¹) ^ 2) (((n : ℝ)⁻¹) ^ 2))) := by
  apply measureReal_anchorRemainderGram_det_lt_le_of_quadratic_margin
    hn e he S anchor x y s hanchor hepsilon hmargin
  · exact frozenHiddenTaylorConditionalReferenceCosineAnchorPopulation_quadratic_lower
      (M := M) hn e he S anchor x y s hanchorDet
        (trace_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_le
          (M := M) hn e he S anchor x y s) (by
            have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
            have hSnonempty : S.Nonempty := ⟨s 0, hanchor 0⟩
            have hScard : 0 < (S.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr hSnonempty
            exact mul_pos (mul_pos (by norm_num) hScard)
              (sq_pos_of_pos (inv_pos.mpr hnreal)))
  · exact hdet

end

end MMNNTrain
