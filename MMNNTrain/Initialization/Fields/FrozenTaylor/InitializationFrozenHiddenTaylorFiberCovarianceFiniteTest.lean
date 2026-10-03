import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceHoeffding

/-!
Finite-family concentration for literal frozen cosine covariance quadratics.

This is the finite-net layer above the fixed-direction product-fibre Hoeffding
tail.  It only performs the standard finite union bound; no population
comparison, chart modulus, or spectral margin is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The event that at least one test direction has a centered literal cosine
covariance quadratic deviation of magnitude at least `epsilon`. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    Set (Fin n → ℝ × (Fin r → ℝ)) :=
  ⋃ i, {rows |
    epsilon ≤ outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
      M e (f i) rows} ∪
    {rows | outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
      M e (f i) rows ≤ -epsilon}

/-- The ordinary finite union bound turns the literal one-direction Hoeffding
estimate into a simultaneous two-sided estimate for a finite test family. -/
theorem
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent_le
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : ι → Lp ℝ 2 normalizedIntervalMeasure) {B epsilon : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent
        M e f epsilon) ≤
      ∑ i : ι, 2 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hupper (i : ι) :
      (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | epsilon ≤
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
            M e (f i) rows} ≤
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) :=
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation_ge_le
      e (f i) hB (hf i) hepsilon
  have hlower (i : ι) :
      (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
          M e (f i) rows ≤ -epsilon} ≤
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) :=
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation_le_neg_le
      e (f i) hB (hf i) hepsilon
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        (outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent
          M e f epsilon) ≤
        ∑ i, (outerFeatureMatrixFiberRowMeasure n r).real
          ({rows | epsilon ≤
            outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
              M e (f i) rows} ∪
            {rows | outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
              M e (f i) rows ≤ -epsilon}) := by
          exact measureReal_iUnion_fintype_le fun i ↦
            {rows | epsilon ≤
              outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
                M e (f i) rows} ∪
              {rows | outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
                M e (f i) rows ≤ -epsilon}
    _ ≤ ∑ i, (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) +
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2)))) := by
          apply Finset.sum_le_sum
          intro i _
          exact (measureReal_union_le _ _).trans
            (add_le_add (hupper i) (hlower i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Outside the finite two-sided bad event, every tested literal covariance
quadratic lies strictly within the selected deviation band. -/
theorem not_mem_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent_iff
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    rows ∉ outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent
        M e f epsilon ↔
      ∀ i, -epsilon <
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e (f i)
            rows ∧
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e (f i)
          rows < epsilon := by
  simp only [outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq, not_exists, not_or, not_le]
  constructor
  · intro h i
    exact ⟨(h i).2, (h i).1⟩
  · intro h i
    exact ⟨(h i).2, (h i).1⟩

end

end MMNNTrain
