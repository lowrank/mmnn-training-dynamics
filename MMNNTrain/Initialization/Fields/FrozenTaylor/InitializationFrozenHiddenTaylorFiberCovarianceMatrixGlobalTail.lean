import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationUniform
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceMatrixConditionalLaw

/-!
Unconditional finite-test concentration for literal frozen cosine covariance.

The polarized complete-row Hoeffding bound is uniform in the common
environment.  This file integrates it through the exact matrix conditional
law, producing the initialization-level finite covariance-matrix tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The matrix-space two-sided entrywise deviation event. -/
def frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet
    {ι : Type*} (epsilon : ℝ) : Set (Matrix ι ι ℝ) :=
  ⋃ i, ⋃ j, {A | epsilon ≤ A i j} ∪ {A | A i j ≤ -epsilon}

/-- The matrix-space two-sided entrywise deviation event is Borel. -/
theorem measurableSet_frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet
    {ι : Type*} [Countable ι] (epsilon : ℝ) :
    MeasurableSet (frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet
      (ι := ι) epsilon) := by
  unfold frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  exact
    (measurableSet_Ici.preimage
      ((measurable_pi_apply j : Measurable (fun row : ι → ℝ ↦ row j)).comp
        (measurable_pi_apply i : Measurable (fun A : Matrix ι ι ℝ ↦ A i)))).union
      (measurableSet_Iic.preimage
        ((measurable_pi_apply j : Measurable (fun row : ι → ℝ ↦ row j)).comp
          (measurable_pi_apply i : Measurable (fun A : Matrix ι ι ℝ ↦ A i))))

/-- The row-space finite matrix bad event is the pullback of its matrix-space
version by the centered covariance matrix. -/
theorem preimage_frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    (fun rows ↦ outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
      M e tests rows) ⁻¹'
        frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon =
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrixBadEvent
        M e tests epsilon := by
  ext rows
  simp only [Set.mem_preimage,
    frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet,
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrixBadEvent,
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent,
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨(i, j), h⟩
  · rintro ⟨⟨i, j⟩, h⟩
    exact ⟨i, j, h⟩

/-- Each fixed common-environment matrix conditional kernel inherits the
polarized finite-test Hoeffding charge. -/
theorem initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel_measureReal
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    {B epsilon : ℝ} (hB : 0 ≤ B) (htests : ∀ i, ‖tests i‖ ≤ B)
    (hepsilon : 0 ≤ epsilon) :
    (initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel
      n r M tests e).real
      (frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon) ≤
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
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M e tests rows) :=
    by
      change Measurable ((fun er :
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ) ×
          (Fin n → ℝ × (Fin r → ℝ)) ↦
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
            M er.1 tests er.2) ∘ (fun rows ↦ (e, rows)))
      apply Measurable.comp
      · exact measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
          tests
      · exact measurable_const.prodMk measurable_id
  rw [initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel_apply]
  rw [map_measureReal_apply hmatrix
    (measurableSet_frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon)]
  rw [preimage_frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet]
  exact
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrixBadEvent_le
      M e tests hB htests hepsilon

/-- The initialized finite centered frozen covariance matrix obeys the
unconditional polarized Hoeffding tail for every deterministic finite test
family. -/
theorem measure_initialization_frozenHiddenTaylorCosineCenteredCovarianceMatrixBadSet_le
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    {B epsilon : ℝ} (hB : 0 ≤ B) (htests : ∀ i, ‖tests i‖ ≤ B)
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z) ∈
          frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon} ≤
      ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) :=
    outerFeatureMatrixEnvironmentTuple n r
  let Y : (InitializationCoordinate n r → ℝ) → Matrix ι ι ℝ := fun z ↦
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M (X z) tests
      (initializationOuterFeatureMatrix n r z)
  let κ := initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel
    n r M tests
  let c := ENNReal.ofReal (∑ ij : (ι × ι), 4 * Real.exp (-(2 * epsilon) ^ 2 /
    (2 * ∑ _k : Fin n,
      boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2))))
  let _ : IsMarkovKernel κ :=
    initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel_isMarkovKernel
      n r M tests
  have hc : 0 ≤ ∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
      (2 * ∑ _k : Fin n,
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2))) := by
    apply Finset.sum_nonneg
    intro ij _
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hconditional : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_frozenHiddenTaylorCosineCenteredCovarianceMatrix_hasCondDistrib
        n r M tests
  have hkernel (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
      κ e (frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon) ≤ c := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    simp only [Measure.real, c, ENNReal.toReal_ofReal hc]
    exact
      initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrixConditionalKernel_measureReal
      M tests e hB htests hepsilon
  change μ (Y ⁻¹' frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon) ≤ c
  exact HasCondDistrib.measure_preimage_le_of_forall hconditional
    (measurableSet_frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon)
    hkernel

end

end MMNNTrain
