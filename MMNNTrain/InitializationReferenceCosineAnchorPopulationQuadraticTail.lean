import MMNNTrain.FiniteFiveMatrixDeterminantStability
import MMNNTrain.InitializationReferenceCosineAnchorPopulationEvent
import MMNNTrain.FiniteFiveGramEntrywisePerturbation
import MMNNTrain.FiniteFiveGramQuadraticMarginDeterminant

/-! A Hoeffding determinant tail from an explicit conditional quadratic margin. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A conditional population quadratic margin transfers through the literal Gram's PSD
entrywise deviation, with no non-quantitative determinant neighborhood. -/
theorem measureReal_anchorRemainderGram_det_lt_le_of_quadratic_margin
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) {gamma epsilon d : ℝ}
    (hepsilon : 0 ≤ epsilon) (hmargin : 0 ≤ gamma - 5 * epsilon)
    (hlower : ∀ a : Fin 5 → ℝ, gamma * dotProduct a a ≤ dotProduct a (Matrix.mulVec
      (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
        (M := M) e S anchor x y s) a))
    (hdet : d ≤ (gamma - 5 * epsilon) ^ 5) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S).real
      {remainder | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) e S anchor remainder x y s).det < d} ≤
      50 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : (Finset.univ \ S : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-((n : ℝ)⁻¹) ^ 2) (((n : ℝ)⁻¹) ^ 2))) := by
  let _ : ∀ k : (Finset.univ \ S : Finset (Fin n)), IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure
      (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S) := by
    unfold frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure
    infer_instance
  calc
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S).real
        {remainder | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
          (M := M) e S anchor remainder x y s).det < d} ≤
        (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S).real
          (finiteFiveGramEntryDeviationBadEvent
            (fun remainder ↦ frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
              (M := M) e S anchor remainder x y s)
            (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
              (M := M) e S anchor x y s) epsilon) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro remainder hfailure
      by_contra hbad
      have hentry := (not_mem_finiteFiveGramEntryDeviationBadEvent_iff
        (fun remainder ↦ frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
          (M := M) e S anchor remainder x y s)
        (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
          (M := M) e S anchor x y s) epsilon remainder).mp hbad
      have hquadratic := Matrix.quadratic_lower_finFive_of_entrywise_abs_sub_le _ _ hlower
        hepsilon hentry
      have hpsd : (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
          (M := M) e S anchor remainder x y s).PosSemidef := by
        unfold frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose
            (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
              (n := n) (r := r) (M := M)
              (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
                (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder)))
              (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
                (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
                  (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder))))
              (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
                (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e
                  (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder)))) s)
      have hdeterminant := finiteFiveGram_det_lower_of_quadratic_margin _ hpsd hmargin hquadratic
      exact (not_lt_of_ge (hdet.trans hdeterminant)) hfailure
    _ = (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S).real
        (finiteFiveGramEntryDeviationBadEvent
          (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredMatrix
            (M := M) e S anchor x y s) 0 epsilon) := by
      rw [finiteFiveAnchorRemainderGramDeviationBadEvent_eq_centered
        (M := M) e S anchor x y s hanchor epsilon]
    _ ≤ _ := measureReal_finiteFiveAnchorRemainderCenteredDeviationBadEvent_le
      hn e he S anchor x y s hepsilon

end

end MMNNTrain
