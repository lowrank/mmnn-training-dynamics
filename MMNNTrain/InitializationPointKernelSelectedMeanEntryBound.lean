import MMNNTrain.InitializationPointKernelSelectedRowGramDeterminantTransfer

/-!
# Uniform entry bound for the selected point-kernel fiber mean

The existing retained-row envelope bounds the exact truncated fiber mean,
independently of the exposed point kernel. Thus only its determinant floor,
not an additional entry bound, is needed for the selected row-Gram tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Every retained complete-row sum is bounded by the number of rows times
the point-score Gram-entry envelope. -/
theorem abs_outerFeatureMatrixFiberPointScoreTruncatedRowSum_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 5) :
    |outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
      e target fixed x a W rows i j| ≤
      (n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W := by
  unfold outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
  calc
    |∑ k : Fin n, outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
        e target fixed x a W i j k (rows k)| ≤
        ∑ k : Fin n,
          |outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
            e target fixed x a W i j k (rows k)| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ _k : Fin n,
        outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W := by
      apply Finset.sum_le_sum
      intro k _
      exact abs_le.mpr
        (outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated_mem_Icc
          hn e target fixed x a W i j k (rows k) R hresidual hW)
    _ = (n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W := by simp

/-- The exact selected-kernel truncated fiber mean has an explicit entry
bound determined only by the residual and outer-weight caps. -/
theorem abs_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Measurable target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (i j : Fin 5) :
    |outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W i j| ≤
      (n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let f : (Fin n → ℝ × (Fin r → ℝ)) → ℝ := fun rows ↦
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
      e target fixed x a W rows i j
  let C := (n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W
  have hmeas : Measurable f := by
    dsimp only [f, outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum]
    apply Finset.measurable_sum
    intro k _
    exact (measurable_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
      e target fixed x a W i j k htarget).comp (measurable_pi_apply k)
  have hbound (rows : Fin n → ℝ × (Fin r → ℝ)) : |f rows| ≤ C :=
    abs_outerFeatureMatrixFiberPointScoreTruncatedRowSum_le
      hn e target fixed x a R W hresidual hW rows i j
  have hint : Integrable f (outerFeatureMatrixFiberRowMeasure n r) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
    filter_upwards with rows
    simpa only [Real.norm_eq_abs] using hbound rows
  change |∫ rows, f rows ∂outerFeatureMatrixFiberRowMeasure n r| ≤ C
  calc
    |∫ rows, f rows ∂outerFeatureMatrixFiberRowMeasure n r| ≤
        ∫ rows, |f rows| ∂outerFeatureMatrixFiberRowMeasure n r :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _rows, C ∂outerFeatureMatrixFiberRowMeasure n r := by
      apply integral_mono_ae hint.norm (integrable_const _)
      filter_upwards with rows
      exact hbound rows
    _ = C := by simp

/-- The selected row-Gram tail needs only a determinant floor for the actual
truncated fiber mean; its entry cap is automatic. -/
theorem measure_initializationSelectedPointKernelRowGram_det_lt_le_of_meanDetOnly
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (R W rho d : ℝ)
    (E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ))
    (hE : MeasurableSet E) (hW : 0 ≤ W) (hrho : 0 ≤ rho)
    (hresidual : ∀ e ∈ E, ∀ y,
      |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hdet : ∀ e ∈ E,
      d + 600 * rho *
        ((n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W + rho) ^ 4 ≤
        (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
          (pointKernelExposedFixed e) x a W).det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (initializationSelectedPointKernelRowGram target x a z).det < d} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r) Eᶜ +
        ENNReal.ofReal
          ((∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
            50 * Real.exp (-rho ^ 2 /
              (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
                (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
                (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)))) := by
  apply measure_initializationSelectedPointKernelRowGram_det_lt_le_of_meanDet
    hn target htarget x a R W
      ((n : ℝ) * outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
      rho d E hE hW
      (mul_nonneg (Nat.cast_nonneg _) (outerFeatureMatrixFiberPointScoreGramEntryEnvelope_nonneg
        n R W)) hrho hresidual
  · intro e he i j
    exact abs_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_le
      hn e target htarget (pointKernelExposedFixed e) x a R W (hresidual e he) hW i j
  · exact hdet

#print axioms measure_initializationSelectedPointKernelRowGram_det_lt_le_of_meanDetOnly

end

end MMNNTrain
