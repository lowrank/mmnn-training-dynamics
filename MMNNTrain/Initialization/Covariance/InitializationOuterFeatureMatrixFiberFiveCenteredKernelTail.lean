import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveConditionalLaw

/-!
Pointwise ENNReal Hoeffding tails for the complete-row conditional kernel.
They are uniform in the common environment, but do not yet prove a simultaneous
matrix event or a strictly positive population margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem measurable_outerFeatureMatrixFiberFiveCenteredDeviation
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation e rows i j) := by
  let f : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
    fun p ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation p.1 p.2 i j
  have hf : Measurable f :=
    measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation i j
  change Measurable (fun rows ↦ f (e, rows))
  exact hf.comp (measurable_const.prodMk measurable_id)

/-- Every common-environment fiber has the upper Hoeffding tail for its
centered complete-row five-mode entry. -/
theorem initializationOuterFeatureMatrixFiberFiveCenteredKernel_measure_Ici_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel n r i j e
      (Set.Ici ε) ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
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
  rw [initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel_apply]
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [map_measureReal_apply
    (measurable_outerFeatureMatrixFiberFiveCenteredDeviation e i j) measurableSet_Ici]
  exact measureReal_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation_ge_le
    hn e i j hε

/-- Every common-environment fiber has the lower Hoeffding tail for its
centered complete-row five-mode entry. -/
theorem initializationOuterFeatureMatrixFiberFiveCenteredKernel_measure_Iic_neg_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel n r i j e
      (Set.Iic (-ε)) ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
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
  rw [initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel_apply]
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [map_measureReal_apply
    (measurable_outerFeatureMatrixFiberFiveCenteredDeviation e i j) measurableSet_Iic]
  exact measureReal_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation_le_neg_le
    hn e i j hε

end

end MMNNTrain
