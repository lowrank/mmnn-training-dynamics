import MMNNTrain.FiniteFiveMatrixDeterminantStability
import MMNNTrain.InitializationReferenceCosineAnchorPopulationEvent

/-! Fixed-anchor determinant tail conditional on a quantitative population margin. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A deterministic conditional-population stability margin turns the literal
anchored Gram into a finite Hoeffding determinant tail. -/
theorem measureReal_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det_lt_le
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) {epsilon d : ℝ}
    (hepsilon : 0 ≤ epsilon) (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hbudget : ∀ i j, epsilon < rho i j)
    (hstable : ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose
        (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
          (M := M) e S anchor x y s) B rho → d ≤ B.det) :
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
      intro remainder hdet
      by_contra hbad
      have hentry := (not_mem_finiteFiveGramEntryDeviationBadEvent_iff
        (fun remainder ↦ frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
          (M := M) e S anchor remainder x y s)
        (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
          (M := M) e S anchor x y s) epsilon remainder).mp hbad
      have hclose : finiteFiveMatrixEntrywiseClose
          (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
            (M := M) e S anchor x y s)
          (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
            (M := M) e S anchor remainder x y s) rho := fun i j ↦
        (hentry i j).trans_lt (hbudget i j)
      exact (not_lt_of_ge (hstable _ hclose)) hdet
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
