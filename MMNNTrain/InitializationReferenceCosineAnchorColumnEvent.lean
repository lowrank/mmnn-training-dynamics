import MMNNTrain.InitializationReferenceCosineAnchorColumnGramMeasurability
import MMNNTrain.InitializationReferenceCosineAnchorRemainderBound

/-! The literal measurable anchor-determinant margin event. -/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The common outer-feature frequency support event is measurable. -/
theorem measurableSet_outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent (n r : ℕ) :
    MeasurableSet (outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r) := by
  unfold outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent
  rw [show {e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ | ∀ q : Fin n,
      |e ⟨.innerFrequency q, by simp [initializationOuterFeatureCoordinates,
        initializationOuterBiasCoordinates, initializationOuterWeightCoordinates]⟩| ≤ 1} =
      ⋂ q : Fin n, {e | |e ⟨.innerFrequency q, by simp [initializationOuterFeatureCoordinates,
        initializationOuterBiasCoordinates, initializationOuterWeightCoordinates]⟩| ≤ 1} by
      ext e
      simp]
  refine MeasurableSet.iInter fun q : Fin n ↦ ?_
  exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const

/-- The exact anchor-determinant event, intersected with its needed frequency support. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
    {n r M : ℕ} (S : Finset (Fin n)) (x y a : ℝ) (s : Fin 5 → Fin n) :
    Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))) :=
  {p | p.1 ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r ∧ a ≤
    (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) p.1 S p.2 x y s).det}

/-- The literal supported anchor-determinant margin event is measurable. -/
theorem measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
    {n r M : ℕ} (S : Finset (Fin n)) (x y a : ℝ) (s : Fin 5 → Fin n) :
    MeasurableSet (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
      (n := n) (r := r) (M := M) S x y a s) := by
  exact (measurableSet_outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r).preimage
      measurable_fst |>.inter
    (measurableSet_le measurable_const
      (measurable_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_det
        (M := M) S x y s))

end

end MMNNTrain
