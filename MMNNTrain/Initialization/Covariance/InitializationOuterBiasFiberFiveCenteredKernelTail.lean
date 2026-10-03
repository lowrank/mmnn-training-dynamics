import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveCenteredConditionalLaw

/-!
ENNReal fixed-fiber tails for the centered five-mode Gram conditional kernel.

These are pointwise bounds for the explicit outer-bias product-phase kernel.
They do not integrate over non-bias environments or provide a population
spectral margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem measurable_sourceTrigonometricFiveNormalizedRowCenteredDeviation_outerBiasFiber
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    Measurable (fun b : Fin n → ℝ ↦
      sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j) := by
  unfold sourceTrigonometricFiveNormalizedRowCenteredDeviation
    sourceTrigonometricFiveNormalizedRowSum
  apply Measurable.sub
  · apply Finset.measurable_sum
    intro k _
    exact measurable_sourceTrigonometricFiveNormalizedRowProduct_outerBiasFiber e i j k
  · exact measurable_const

/-- On each frozen non-bias environment fiber, the centered five-mode Gram
conditional kernel has the upper Hoeffding tail in `ENNReal` form. -/
theorem initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel_measure_Ici_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel n r i j e (Set.Ici ε) ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  let _ : IsFiniteMeasure (outerBiasFiberPhaseMeasure n) := by
    unfold outerBiasFiberPhaseMeasure
    infer_instance
  rw [initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel_apply]
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [map_measureReal_apply
    (measurable_sourceTrigonometricFiveNormalizedRowCenteredDeviation_outerBiasFiber e i j)
    measurableSet_Ici]
  exact measureReal_sourceTrigonometricFiveNormalizedRowCenteredDeviation_ge_le hn e i j hε

/-- On each frozen non-bias environment fiber, the centered five-mode Gram
conditional kernel has the lower Hoeffding tail in `ENNReal` form. -/
theorem initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel_measure_Iic_neg_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel n r i j e (Set.Iic (-ε)) ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  let _ : IsFiniteMeasure (outerBiasFiberPhaseMeasure n) := by
    unfold outerBiasFiberPhaseMeasure
    infer_instance
  rw [initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel_apply]
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [map_measureReal_apply
    (measurable_sourceTrigonometricFiveNormalizedRowCenteredDeviation_outerBiasFiber e i j)
    measurableSet_Iic]
  exact measureReal_sourceTrigonometricFiveNormalizedRowCenteredDeviation_le_neg_le hn e i j hε

end

end MMNNTrain
