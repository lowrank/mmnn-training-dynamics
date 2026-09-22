import MMNNTrain.InitializationReferenceCosineAnchorDirectTail
import MMNNTrain.InitializationReferenceCosineAnchorPopulationAdaptiveTail

/-! Direct transport of an anchor margin to the adaptive literal minor event. -/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A direct anchor margin controls the adaptive literal minor event without a row-tail charge. -/
theorem measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_direct_anchor_margin
    {n r M : ℕ} (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hs : Function.Injective s) (hanchor : ∀ i, s i ∈ S)
    {a traceCap d : ℝ} (ha : 0 ≤ a)
    (E : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))))
    (hE : MeasurableSet E)
    (hanchorDet : ∀ p ∈ E, a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) p.1 S p.2 x y s).det)
    (htrace : ∀ p ∈ E, (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) p.1 S p.2 x y s).trace ≤ traceCap) (htraceCap : 0 < traceCap)
    (hfloor : d ≤ (a / traceCap ^ 4) ^ 5) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y d)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
          initializationOuterFeatureAnchorRows n r S z)) Eᶜ := by
  apply measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_anchorTail
    x y d s hs
  apply measure_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det_lt_le_of_anchor
    S x y d s
  exact measure_initialization_anchorRemainderGram_det_lt_le_of_direct_anchor_margin
    S x y s hanchor ha E hE hanchorDet htrace htraceCap hfloor

end

end MMNNTrain
