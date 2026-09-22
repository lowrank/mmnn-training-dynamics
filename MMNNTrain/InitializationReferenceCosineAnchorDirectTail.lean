import MMNNTrain.InitializationReferenceCosineAnchorDirectDeterminant
import MMNNTrain.InitializationReferenceCosineAnchorPopulationTailBridge

/-! A literal anchor margin controls every complementary-row completion. -/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A measurable anchor determinant-and-trace event directly controls the literal minor tail. -/
theorem measure_initialization_anchorRemainderGram_det_lt_le_of_direct_anchor_margin
    {n r M : ℕ} (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) {a traceCap d : ℝ} (ha : 0 ≤ a)
    (E : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))))
    (hE : MeasurableSet E)
    (hanchorDet : ∀ p ∈ E, a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) p.1 S p.2 x y s).det)
    (htrace : ∀ p ∈ E, (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) p.1 S p.2 x y s).trace ≤ traceCap) (htraceCap : 0 < traceCap)
    (hfloor : d ≤ (a / traceCap ^ 4) ^ 5) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
        (initializationOuterFeatureAnchorRows n r S z)
        (initializationOuterFeatureRemainderRows n r S z) x y s).det < d} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
          initializationOuterFeatureAnchorRows n r S z)) Eᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerFeatureMatrixEnvironmentTuple n r z, initializationOuterFeatureAnchorRows n r S z)
  have hX : Measurable X := by
    dsimp only [X]
    apply Measurable.prodMk
    · unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply _
    · exact measurable_initializationOuterFeatureAnchorRows n r S
  have hsubset :
      {z | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
        (initializationOuterFeatureAnchorRows n r S z)
        (initializationOuterFeatureRemainderRows n r S z) x y s).det < d} ⊆ X ⁻¹' Eᶜ := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_compl_iff]
    intro hzE
    have hgood := frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det_lower
      (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
      (initializationOuterFeatureAnchorRows n r S z)
      (initializationOuterFeatureRemainderRows n r S z) x y s hanchor ha
      (hanchorDet (X z) hzE) (htrace (X z) hzE) htraceCap
    exact (not_lt_of_ge (hfloor.trans hgood)) hz
  change μ _ ≤ μ.map X Eᶜ
  calc
    μ _ ≤ μ (X ⁻¹' Eᶜ) := measure_mono hsubset
    _ = μ.map X Eᶜ := (Measure.map_apply hX hE.compl).symm

end

end MMNNTrain
