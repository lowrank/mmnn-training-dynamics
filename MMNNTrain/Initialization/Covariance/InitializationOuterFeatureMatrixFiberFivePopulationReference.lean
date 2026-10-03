import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixConditionalLaw
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCentered
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveInitializedGramMargin
import Mathlib.MeasureTheory.Integral.Prod

/-!
The unconditional complete-row five-mode population reference.

This file identifies the deterministic reference covariance canonically as the
unconditional mean of the actual complete-row Gram.  It does not prove that
the reference has positive determinant or that the environment-dependent
conditional mean converges to it with high probability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The complete-row normalized five-mode summand is integrable under the
product of the common-environment and complete-row laws. -/
theorem integrable_uncurry_outerFeatureMatrixFiberFiveNormalizedRowSum
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) :
    Integrable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum p.1 p.2 i j)
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r)).prod
        (outerFeatureMatrixFiberRowMeasure n r)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hmeas :=
    measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
      (n := n) (r := r) i j
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  calc
    |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum p.1 p.2 i j| ≤
        ∑ k, |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct p.1 i j k (p.2 k)| := by
      exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ _k : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      exact abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one
        hn p.1 i j k (p.2 k)
    _ = (n : ℝ) := by simp

/-- The deterministic unconditional population reference for the complete-row
five-mode Gram. -/
def initializationOuterFeatureMatrixFiberFivePopulationReference
    (n r : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j
    ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))

/-- The deterministic population reference is also the unconditional mean of
the actual complete-row normalized Gram. -/
theorem initializationOuterFeatureMatrixFiberFivePopulationReference_apply_eq_integral_gram
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) :
    initializationOuterFeatureMatrixFiberFivePopulationReference n r i j =
      ∫ z, initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z i j
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := outerFeatureMatrixEnvironmentTuple n r
  let R := initializationOuterFeatureMatrix n r
  let ν := outerFeatureMatrixFiberRowMeasure n r
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure ν := by
    dsimp [ν]
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let f : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
    fun p ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum p.1 p.2 i j
  have hE : Measurable E := by
    dsimp [E, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _
      (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r))
  have hR : Measurable R := by
    simpa only [R] using measurable_initializationOuterFeatureMatrix n r
  have hrowmap : μ.map R = ν := by
    simpa only [μ, R, ν, outerFeatureMatrixFiberRowMeasure] using
      initialization_outerFeatureMatrix_map_eq_pi_rowPair n r
  have hjoint : μ.map (fun z ↦ (E z, R z)) = (μ.map E).prod ν := by
    calc
      μ.map (fun z ↦ (E z, R z)) = (μ.map E).prod (μ.map R) :=
        (initialization_outerFeatureMatrix_indepFun_environment n r).symm.map_prod_eq_prod_map_map
          hE.aemeasurable hR.aemeasurable
      _ = (μ.map E).prod ν := by rw [hrowmap]
  have hf : Integrable f ((μ.map E).prod ν) := by
    simpa only [f, μ, E, ν] using
      integrable_uncurry_outerFeatureMatrixFiberFiveNormalizedRowSum (n := n) (r := r) hn i j
  have hfmap : AEStronglyMeasurable f (μ.map (fun z ↦ (E z, R z))) := by
    rw [hjoint]
    exact hf.aestronglyMeasurable
  have hmean : Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j) :=
    measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean (n := n) (r := r) i j
  unfold initializationOuterFeatureMatrixFiberFivePopulationReference
  change (∫ z, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean (E z) i j ∂μ) =
    ∫ z, f (E z, R z) ∂μ
  calc
    ∫ z, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean (E z) i j ∂μ =
        ∫ e, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j ∂μ.map E :=
      (MeasureTheory.integral_map hE.aemeasurable hmean.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂(μ.map E).prod ν := by
      exact (MeasureTheory.integral_prod f hf).symm
    _ = ∫ p, f p ∂μ.map (fun z ↦ (E z, R z)) := by rw [hjoint]
    _ = ∫ z, f (E z, R z) ∂μ := by
      exact MeasureTheory.integral_map (hE.prodMk hR).aemeasurable hfmap

end

end MMNNTrain
