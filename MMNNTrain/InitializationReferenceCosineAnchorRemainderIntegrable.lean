import MMNNTrain.InitializationReferenceCosineAnchorColumnGram
import MMNNTrain.InitializationReferenceCosineAnchorRemainderBound

/-! Integrability of the bounded complementary products. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Each complementary product is integrable under its literal product-row law. -/
theorem integrable_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i j : Fin 5) (k : (Finset.univ \ S : Finset (Fin n))) :
    Integrable (fun rows ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j k (rows k))
      (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S) := by
  let μ := frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S
  let _ : ∀ l : (Finset.univ \ S : Finset (Fin n)), IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r l)) := fun _ ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ, frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure]
    infer_instance
  refine Integrable.of_bound
    ((measurable_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
      (M := M) e S anchor x y s i j k).comp (measurable_pi_apply k)).aestronglyMeasurable
    (((n : ℝ)⁻¹) ^ 2) ?_
  filter_upwards with rows
  rw [Real.norm_eq_abs]
  exact abs_le.mpr
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct_mem_Icc_inv_sq
      (M := M) hn e he S anchor x y s i j k (rows k))

end

end MMNNTrain
