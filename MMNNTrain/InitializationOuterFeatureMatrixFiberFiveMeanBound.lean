import MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD

/-!
Uniform entry bounds for the complete-row five-mode population means.

The bounds are a boundedness input for a future common-environment covariance
tail.  They do not provide that tail or a strictly positive population margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Every entry of a fixed-environment complete-row five-mode mean has
absolute value at most the width. -/
theorem abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_le_width
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j| ≤ (n : ℝ) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hintegrable : Integrable (fun rows ↦
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j)
      (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum
    apply integrable_finsetSum Finset.univ
    intro k _
    have hmeas := measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
      e i j k
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    exact abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one
      hn e i j k (rows k)
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
  calc
    |∫ rows, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j
        ∂outerFeatureMatrixFiberRowMeasure n r| ≤
        ∫ rows, |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j|
          ∂outerFeatureMatrixFiberRowMeasure n r :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _rows, (n : ℝ) ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply integral_mono_ae hintegrable.norm (integrable_const _)
      filter_upwards with rows
      calc
        |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum e rows i j| ≤
            ∑ k, |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
              e i j k (rows k)| :=
          Finset.abs_sum_le_sum_abs _ Finset.univ
        _ ≤ ∑ _k : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          exact abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one
            hn e i j k (rows k)
        _ = (n : ℝ) := by simp
    _ = (n : ℝ) := by simp

/-- Every entry of the initialized complete-row five-mode mean has absolute
value at most the width. -/
theorem abs_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply_le_width
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (i j : Fin 5) :
    |initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j| ≤ (n : ℝ) := by
  change |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
    (outerFeatureMatrixEnvironmentTuple n r z) i j| ≤ (n : ℝ)
  exact abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_le_width hn
    (outerFeatureMatrixEnvironmentTuple n r z) i j

/-- Every canonical complete-row five-mode population-reference entry has
absolute value at most the width. -/
theorem abs_initializationOuterFeatureMatrixFiberFivePopulationReference_apply_le_width
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) :
    |initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤ (n : ℝ) := by
  unfold initializationOuterFeatureMatrixFiberFivePopulationReference
  calc
    |∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))| ≤
        ∫ z, |initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j|
          ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _z, (n : ℝ)
          ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
      apply integral_mono_ae
        (integrable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply hn i j).norm
        (integrable_const _)
      filter_upwards with z
      exact abs_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply_le_width hn z i j
    _ = (n : ℝ) := by simp

end

end MMNNTrain
