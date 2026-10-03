import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceMatrixGlobalTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberSineCovarianceMatrixConditionalLaw

/-!
Unconditional finite-test concentration for literal frozen sine covariance.

The finite matrix event is shared with the cosine side because it is only an
entrywise Borel set of real matrices.  The sine-specific work is the exact
product conditional law and its polarized fibre charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The sine finite covariance matrix uses the common entrywise matrix bad
set already defined for the cosine side. -/
abbrev frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet
    {ι : Type*} (epsilon : ℝ) : Set (Matrix ι ι ℝ) :=
  frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon

/-- The common matrix-space two-sided entrywise deviation event is Borel. -/
theorem measurableSet_frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet
    {ι : Type*} [Countable ι] (epsilon : ℝ) :
    MeasurableSet (frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet
      (ι := ι) epsilon) :=
  measurableSet_frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon

/-- The row-space finite sine matrix bad event is the pullback of the shared
matrix-space event by the centered sine covariance matrix. -/
theorem preimage_frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    (fun rows ↦ outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
      M e tests rows) ⁻¹'
        frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon =
      outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrixBadEvent
        M e tests epsilon := by
  ext rows
  simp only [Set.mem_preimage,
    frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet,
    outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrixBadEvent,
    outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearFiniteTwoSidedBadEvent,
    outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨(i, j), h⟩
  · rintro ⟨⟨i, j⟩, h⟩
    exact ⟨i, j, h⟩

/-- Each fixed common-environment sine matrix conditional kernel inherits the
polarized finite-test Hoeffding charge. -/
theorem initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel_measureReal
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    {B epsilon : ℝ} (hB : 0 ≤ B) (htests : ∀ i, ‖tests i‖ ≤ B)
    (hepsilon : 0 ≤ epsilon) :
    (initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel
      n r M tests e).real
      (frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon) ≤
      ∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hmatrix : Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M e tests rows) :=
    by
      change Measurable ((fun er :
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ) ×
          (Fin n → ℝ × (Fin r → ℝ)) ↦
          outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
            M er.1 tests er.2) ∘ (fun rows ↦ (e, rows)))
      apply Measurable.comp
      · exact measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
          tests
      · exact measurable_const.prodMk measurable_id
  rw [initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel_apply]
  rw [map_measureReal_apply hmatrix
    (measurableSet_frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon)]
  rw [preimage_frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet]
  exact
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrixBadEvent_le
      M e tests hB htests hepsilon

/-- The initialized finite centered frozen sine covariance matrix obeys the
unconditional polarized Hoeffding tail for every deterministic finite test
family. -/
theorem measure_initialization_frozenHiddenTaylorSineCenteredCovarianceMatrixBadSet_le
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    {B epsilon : ℝ} (hB : 0 ≤ B) (htests : ∀ i, ‖tests i‖ ≤ B)
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z) ∈
          frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon} ≤
      ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) :=
    outerFeatureMatrixEnvironmentTuple n r
  let Y : (InitializationCoordinate n r → ℝ) → Matrix ι ι ℝ := fun z ↦
    outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M (X z) tests
      (initializationOuterFeatureMatrix n r z)
  let κ := initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel
    n r M tests
  let c := ENNReal.ofReal (∑ ij : (ι × ι), 4 * Real.exp (-(2 * epsilon) ^ 2 /
    (2 * ∑ _k : Fin n,
      boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2))))
  let _ : IsMarkovKernel κ :=
    initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel_isMarkovKernel
      n r M tests
  have hc : 0 ≤ ∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
      (2 * ∑ _k : Fin n,
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2))) := by
    apply Finset.sum_nonneg
    intro ij _
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hconditional : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_frozenHiddenTaylorSineCenteredCovarianceMatrix_hasCondDistrib
        n r M tests
  have hkernel (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
      κ e (frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon) ≤ c := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    simp only [Measure.real, c, ENNReal.toReal_ofReal hc]
    exact
      initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel_measureReal
        M tests e hB htests hepsilon
  change μ (Y ⁻¹' frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon) ≤ c
  exact HasCondDistrib.measure_preimage_le_of_forall hconditional
    (measurableSet_frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon)
    hkernel

end

end MMNNTrain
