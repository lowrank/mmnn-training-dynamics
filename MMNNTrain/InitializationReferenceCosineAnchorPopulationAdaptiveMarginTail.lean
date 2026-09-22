import MMNNTrain.InitializationReferenceCosineAnchorPopulationAdaptiveTail

/-! Conditional population margins give a literal adaptive-minor tail. -/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A measurable anchored conditional-population margin yields a tail for the
literal adaptive reference-cosine determinant event. -/
theorem measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_populationMargin
    {n r M : ℕ} (hn : n ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hs : Function.Injective s) (hanchor : ∀ i, s i ∈ S)
    {epsilon d : ℝ} (hepsilon : 0 ≤ epsilon)
    (E : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))))
    (hE : MeasurableSet E) (rho :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) →
        Matrix (Fin 5) (Fin 5) ℝ)
    (hsupport : ∀ p ∈ E, p.1 ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hbudget : ∀ p ∈ E, ∀ i j, epsilon < rho p i j)
    (hstable : ∀ p ∈ E, ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose
        (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
          (M := M) p.1 S p.2 x y s) B (rho p) → d ≤ B.det) :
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
  exact
    measure_initialization_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det_lt_le
      hn S x y s hanchor hepsilon E hE rho hsupport hbudget hstable

end

end MMNNTrain
