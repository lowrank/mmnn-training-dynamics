import MMNNTrain.FiniteFiveGramTwoSidedUnion
import MMNNTrain.InitializationReferenceCosineAnchorRemainderHoeffdingLower

/-! Simultaneous entrywise concentration for an anchored complementary Gram. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The matrix of centered complementary reference-cosine Gram sums. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredMatrix
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n)
    (rows : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredDeviation
    (M := M) e S anchor x y s i j rows

/-- The literal anchored complementary Gram has a simultaneous 25-entry
Hoeffding bound around its conditional product-fibre mean. -/
theorem measureReal_finiteFiveAnchorRemainderCenteredDeviationBadEvent_le
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S).real
      (finiteFiveGramEntryDeviationBadEvent
        (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredMatrix
          (M := M) e S anchor x y s) 0 epsilon) ≤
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
  apply measureReal_finiteFiveGramEntryDeviationBadEvent_le_fifty_mul
  · intro i j
    simp only [frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredMatrix,
      Matrix.zero_apply, sub_zero]
    refine (measureReal_mono ?_).trans
      (measureReal_anchorRemainderCentered_ge_le
        (M := M) hn e he S anchor x y s i j hepsilon)
    intro rows hrows
    change epsilon <
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredDeviation
        (M := M) e S anchor x y s i j rows at hrows
    simpa only [Set.mem_ofPred_eq] using le_of_lt hrows
  · intro i j
    simp only [frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredMatrix,
      Matrix.zero_apply, sub_zero]
    refine (measureReal_mono ?_).trans
      (measureReal_anchorRemainderCentered_le_neg_le
        (M := M) hn e he S anchor x y s i j hepsilon)
    intro rows hrows
    change frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredDeviation
      (M := M) e S anchor x y s i j rows < -epsilon at hrows
    simpa only [Set.mem_ofPred_eq] using le_of_lt hrows

end

end MMNNTrain
