import MMNNTrain.InitializationReferenceCosineAnchorPopulationBridge
import MMNNTrain.InitializationReferenceCosineAnchorRemainderEntrywise

/-! Event-level bridge from literal anchored Grams to centered product sums. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The literal Gram deviation event is exactly the centered-complement event
around its anchored conditional population matrix. -/
theorem finiteFiveAnchorRemainderGramDeviationBadEvent_eq_centered
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) (epsilon : ℝ) :
    finiteFiveGramEntryDeviationBadEvent
        (fun remainder ↦ frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
          (M := M) e S anchor remainder x y s)
        (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
          (M := M) e S anchor x y s) epsilon =
      finiteFiveGramEntryDeviationBadEvent
        (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredMatrix
          (M := M) e S anchor x y s) 0 epsilon := by
  ext remainder
  simp only [finiteFiveGramEntryDeviationBadEvent, finiteFiveEntryBadEvent,
    Set.mem_iUnion, Set.mem_ofPred_eq,
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredMatrix,
    Matrix.zero_apply, sub_zero]
  constructor
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rw [← frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_apply_sub_population_eq
      (M := M) e S anchor remainder x y s hanchor i j]
    exact hij
  · rintro ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rw [frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_apply_sub_population_eq
      (M := M) e S anchor remainder x y s hanchor i j]
    exact hij

end

end MMNNTrain
