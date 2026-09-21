import MMNNTrain.InitializationReferenceCosineAnchorDeterminantTailTransport
import MMNNTrain.InitializationReferenceCosineAnchorPopulationAdaptiveTail

/-! An anchor-determinant event controls the literal adaptive-minor tail. -/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The adaptive reference-cosine determinant tail needs only the complement of a measurable
anchor-determinant event and the explicit complementary-row Hoeffding charge. -/
theorem measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_anchor_det_lower
    {n r M : ℕ} (hn : n ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hs : Function.Injective s) (hanchor : ∀ i, s i ∈ S)
    {a epsilon d : ℝ}
    (E : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))))
    (hE : MeasurableSet E)
    (hsupport : ∀ p ∈ E, p.1 ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hanchorDet : ∀ p ∈ E, a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) p.1 S p.2 x y s).det)
    (hmargin : 0 ≤ a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4 - 5 * epsilon)
    (hepsilon : 0 ≤ epsilon)
    (hdet : d ≤ (a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4 - 5 * epsilon) ^ 5) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y d)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
          initializationOuterFeatureAnchorRows n r S z)) Eᶜ +
        ENNReal.ofReal (50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : (Finset.univ \ S : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-((n : ℝ)⁻¹) ^ 2) (((n : ℝ)⁻¹) ^ 2)))) := by
  apply measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_anchorTail x y d s hs
  apply measure_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det_lt_le_of_anchor
    S x y d s
  exact measure_initialization_anchorRemainderGram_det_lt_le_of_anchor_det_lower
    hn S x y s hanchor E hE hsupport hanchorDet hmargin hepsilon hdet

end

end MMNNTrain
