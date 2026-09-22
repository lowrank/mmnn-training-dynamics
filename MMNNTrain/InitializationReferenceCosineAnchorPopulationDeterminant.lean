import MMNNTrain.InitializationReferenceCosineAnchorColumnTraceBound
import MMNNTrain.InitializationReferenceCosineAnchorPopulationQuadraticMargin

/-! A population determinant margin from the anchor determinant alone. -/

namespace MMNNTrain

noncomputable section

/-- Once the anchor set contains the five selected rows, its deterministic trace ceiling removes
the trace hypothesis from the conditional-population determinant reduction. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorPopulation_det_lower_of_anchor_det_lower
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hS : ∀ i, s i ∈ S) {d : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det) :
    (d / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5 ≤
      (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
        (M := M) e S anchor x y s).det := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hSnonempty : S.Nonempty := ⟨s 0, hS 0⟩
  have hScard : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSnonempty
  have hcap : 0 < 5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
    exact mul_pos (mul_pos (by norm_num) hScard)
      (sq_pos_of_pos (inv_pos.mpr hnreal))
  exact frozenHiddenTaylorConditionalReferenceCosineAnchorPopulation_det_lower
    (M := M) hn e he S anchor x y s hd hdet
      (trace_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_le
        (M := M) hn e he S anchor x y s) hcap

end

end MMNNTrain
