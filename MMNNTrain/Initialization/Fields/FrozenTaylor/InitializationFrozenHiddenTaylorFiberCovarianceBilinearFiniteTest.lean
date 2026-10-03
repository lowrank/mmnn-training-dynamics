import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceFiniteTest

/-!
Finite-family concentration for bilinear literal frozen cosine covariance entries.

Every off-diagonal entry is reduced by real polarization to the existing
quadratic finite-test event for the sum and difference directions.  No new
independence or concentration theorem is introduced here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The two quadratic directions that polarize a finite family of bilinear
covariance entries. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections
    {ι : Type*}
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    Sum ι ι → Lp ℝ 2 normalizedIntervalMeasure
  | .inl i => f i + g i
  | .inr i => f i - g i

/-- The event that one member of a finite family of centered literal bilinear
covariance entries exceeds the selected two-sided deviation threshold. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    Set (Fin n → ℝ × (Fin r → ℝ)) :=
  ⋃ i, {rows |
    epsilon ≤ outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation
      M e (f i) (g i) rows} ∪
    {rows | outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation
      M e (f i) (g i) rows ≤ -epsilon}

/-- A bilinear deviation of size `epsilon` forces a quadratic deviation of
size `2 * epsilon` in one of its two polarization directions. -/
theorem
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent_subset
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent M e f g epsilon ⊆
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent M e
        (outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections f g)
        (2 * epsilon) := by
  intro rows hrows
  simp only [outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq] at hrows
  simp only [outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq]
  rcases hrows with ⟨i, hupper | hlower⟩
  · by_cases hplus : 2 * epsilon ≤
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e (f i + g i)
          rows
    · exact ⟨.inl i, Or.inl (by
        simpa [outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections] using hplus)⟩
    · refine ⟨.inr i, Or.inr ?_⟩
      unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation at hupper
      have hlt := lt_of_not_ge hplus
      have hminus :
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e (f i - g i)
            rows ≤ -(2 * epsilon) := by
        linarith
      simpa [outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections] using hminus
  · by_cases hplus :
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e (f i + g i)
          rows ≤ -(2 * epsilon)
    · exact ⟨.inl i, Or.inr (by
        simpa [outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections] using hplus)⟩
    · refine ⟨.inr i, Or.inl ?_⟩
      unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation at hlower
      have hlt := lt_of_not_ge hplus
      have hminus :
          2 * epsilon ≤
            outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e
              (f i - g i) rows := by
        linarith
      simpa [outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections] using hminus

/-- The existing quadratic finite-test bound therefore controls every finite
family of literal bilinear covariance entries through its polarized directions. -/
theorem
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent_le
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) {B epsilon : ℝ}
    (hB : 0 ≤ B)
    (hfg : ∀ i, ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections f g i‖ ≤ B)
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent M e f g
        epsilon) ≤
      ∑ ij : ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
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
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        (outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent M e f g
          epsilon) ≤
        (outerFeatureMatrixFiberRowMeasure n r).real
          (outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent M e
            (outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections f g)
            (2 * epsilon)) :=
      measureReal_mono
        (outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent_subset
          M e f g epsilon)
        (measure_ne_top _ _)
    _ ≤ ∑ i : Sum ι ι, 2 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) :=
      measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticFiniteTwoSidedBadEvent_le
        (B := B) (epsilon := 2 * epsilon) M e
        (outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections f g)
        hB hfg (by linarith)
    _ = ∑ ij : ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) := by
      simp
      ring

/-- Outside the two-sided event, every tested centered bilinear covariance
entry lies in the corresponding open deviation interval. -/
theorem not_mem_outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent_iff
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    rows ∉ outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent
        M e f g epsilon ↔
      ∀ i, -epsilon <
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation M e (f i)
            (g i) rows ∧
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation M e (f i)
          (g i) rows < epsilon := by
  simp only [outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq, not_exists, not_or, not_le]
  constructor
  · intro h i
    exact ⟨(h i).2, (h i).1⟩
  · intro h i
    exact ⟨(h i).2, (h i).1⟩

end

end MMNNTrain
