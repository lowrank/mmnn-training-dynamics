import MMNNTrain.FiniteEmpiricalMeanHoeffding
import MMNNTrain.InitializationReferenceCosineAnchorRemainderBound

/-! Hoeffding concentration for a literal anchored complementary Gram entry. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The exact product measure on the complementary outer-feature rows. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure
    (n r : ℕ) (S : Finset (Fin n)) :
    Measure ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) :=
  Measure.pi fun k ↦
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)

/-- The centered complementary sum for one literal reference-cosine Gram entry. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredDeviation
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i j : Fin 5)
    (rows : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) : ℝ :=
  ∑ k, (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
    (M := M) e S anchor x y s i j k (rows k) -
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S)[fun rows ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j k (rows k)])

/-- Conditional on a common environment and anchor block, one complementary
reference-cosine Gram entry has its product-fibre Hoeffding upper tail. -/
theorem
    measureReal_anchorRemainderCentered_ge_le
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i j : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S).real
      {rows | epsilon ≤
        frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderCenteredDeviation
          (M := M) e S anchor x y s i j rows} ≤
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
    measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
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
