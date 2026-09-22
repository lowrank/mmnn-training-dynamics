import MMNNTrain.FiniteEmpiricalMeanHoeffdingTwoSided
import MMNNTrain.InitializationReferenceCosineAnchorRemainderHoeffding

/-! Lower product-fibre Hoeffding tail for anchored complementary Gram entries. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The anchored complementary Gram entry has the matching lower Hoeffding tail. -/
theorem
    measureReal_anchorRemainderCentered_le_neg_le
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i j : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S).real
      {rows | frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredDeviation
        (M := M) e S anchor x y s i j rows ≤ -epsilon} ≤
      Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : (Finset.univ \ S : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-((n : ℝ)⁻¹) ^ 2) (((n : ℝ)⁻¹) ^ 2))) := by
  let _ : ∀ k : (Finset.univ \ S : Finset (Fin n)), IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  simpa only [frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure,
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredDeviation] using
    measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k : (Finset.univ \ S : Finset (Fin n)) ↦
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦ frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j k (rows k))
      (iIndepFun_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j)
      (fun k ↦
        ((measurable_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
          (M := M) e S anchor x y s i j k).comp (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct_mem_Icc_inv_sq
          hn e he S anchor x y s i j k (rows k))
      hepsilon

end

end MMNNTrain
