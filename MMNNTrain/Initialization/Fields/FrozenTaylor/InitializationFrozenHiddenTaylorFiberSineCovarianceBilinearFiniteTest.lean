import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberSineCovarianceFiniteTest

/-!
Finite-family concentration for bilinear literal frozen sine covariance entries.

Every off-diagonal entry is reduced by real polarization to the existing
quadratic sine finite-test event.  No additional concentration principle is
introduced.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The two quadratic directions that polarize a finite family of bilinear
sine covariance entries. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorSinePolarizationDirections
    {ι : Type*}
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    Sum ι ι → Lp ℝ 2 normalizedIntervalMeasure
  | .inl i => f i + g i
  | .inr i => f i - g i

/-- The event that one member of a finite family of centered literal bilinear
sine covariance entries exceeds the selected two-sided deviation threshold. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    Set (Fin n → ℝ × (Fin r → ℝ)) :=
  ⋃ i, {rows |
    epsilon ≤ outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation
      M e (f i) (g i) rows} ∪
    {rows | outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation
      M e (f i) (g i) rows ≤ -epsilon}

/-- A bilinear sine deviation of size `epsilon` forces a quadratic deviation
of size `2 * epsilon` in one of its two polarization directions. -/
theorem
    outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent_subset
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent M e f g epsilon ⊆
      outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticFiniteTwoSidedBadEvent M e
        (outerFeatureMatrixFiberFrozenHiddenTaylorSinePolarizationDirections f g)
        (2 * epsilon) := by
  intro rows hrows
  simp only [outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq] at hrows
  simp only [outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticFiniteTwoSidedBadEvent,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq]
  rcases hrows with ⟨i, hupper | hlower⟩
  · by_cases hplus : 2 * epsilon ≤
        outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticCenteredDeviation M e (f i + g i)
          rows
    · exact ⟨.inl i, Or.inl (by
        simpa [outerFeatureMatrixFiberFrozenHiddenTaylorSinePolarizationDirections] using hplus)⟩
    · refine ⟨.inr i, Or.inr ?_⟩
      unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation at hupper
      have hlt := lt_of_not_ge hplus
      have hminus :
          outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticCenteredDeviation M e (f i - g i)
            rows ≤ -(2 * epsilon) := by
        linarith
      simpa [outerFeatureMatrixFiberFrozenHiddenTaylorSinePolarizationDirections] using hminus
  · by_cases hplus :
        outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticCenteredDeviation M e (f i + g i)
          rows ≤ -(2 * epsilon)
    · exact ⟨.inl i, Or.inr (by
        simpa [outerFeatureMatrixFiberFrozenHiddenTaylorSinePolarizationDirections] using hplus)⟩
    · refine ⟨.inr i, Or.inl ?_⟩
      unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation at hlower
      have hlt := lt_of_not_ge hplus
      have hminus :
          2 * epsilon ≤
            outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticCenteredDeviation M e
              (f i - g i) rows := by
        linarith
      simpa [outerFeatureMatrixFiberFrozenHiddenTaylorSinePolarizationDirections] using hminus

/-- The existing quadratic finite-test bound therefore controls every finite
family of literal bilinear sine covariance entries through polarization. -/
theorem
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent_le
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) {B epsilon : ℝ}
    (hB : 0 ≤ B)
    (hfg : ∀ i,
      ‖outerFeatureMatrixFiberFrozenHiddenTaylorSinePolarizationDirections f g i‖ ≤ B)
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent M e f g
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
        (outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent M e f g
          epsilon) ≤
        (outerFeatureMatrixFiberRowMeasure n r).real
          (outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticFiniteTwoSidedBadEvent M e
            (outerFeatureMatrixFiberFrozenHiddenTaylorSinePolarizationDirections f g)
            (2 * epsilon)) :=
      measureReal_mono
        (outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent_subset
          M e f g epsilon)
        (measure_ne_top _ _)
    _ ≤ ∑ i : Sum ι ι, 2 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) :=
      measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticFiniteTwoSidedBadEvent_le
        (B := B) (epsilon := 2 * epsilon) M e
        (outerFeatureMatrixFiberFrozenHiddenTaylorSinePolarizationDirections f g)
        hB hfg (by linarith)
    _ = ∑ ij : ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) := by
      simp
      ring

/-- Outside the two-sided event, every tested centered bilinear sine
covariance entry lies in the corresponding open deviation interval. -/
theorem not_mem_outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent_iff
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f g : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    rows ∉ outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent
        M e f g epsilon ↔
      ∀ i, -epsilon <
          outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation M e (f i)
            (g i) rows ∧
        outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation M e (f i)
          (g i) rows < epsilon := by
  simp only [outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq, not_exists, not_or, not_le]
  constructor
  · intro h i
    exact ⟨(h i).2, (h i).1⟩
  · intro h i
    exact ⟨(h i).2, (h i).1⟩

end

end MMNNTrain
