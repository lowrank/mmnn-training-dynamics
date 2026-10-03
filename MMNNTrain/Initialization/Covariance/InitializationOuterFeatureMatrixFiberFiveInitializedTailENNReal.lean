import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationUniform
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCenteredKernelTail

/-!
Unconditional one-entry tails for the initialized complete-row five-mode Gram
statistic.  This integrates the uniform conditional Hoeffding tail, but does
not establish a simultaneous finite-matrix event or positive population gap.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The initialized complete-row centered five-mode entry has the upper
Hoeffding tail obtained by integrating its conditional product kernel. -/
theorem initializationOuterFeatureMatrixFiberFiveCenteredDeviation_measure_Ici_le
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ε ≤ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
        (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
          i j} ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  let _ : IsMarkovKernel
      (initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel n r i j) :=
    initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel_isMarkovKernel
      n r i j
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    ((fun z ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
      (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) i j) ⁻¹'
      Set.Ici ε) ≤ _
  exact HasCondDistrib.measure_preimage_le_of_forall
    (initialization_outerFeatureMatrixFiberFiveCenteredDeviation_hasCondDistrib n r i j)
    measurableSet_Ici
    (fun e ↦ initializationOuterFeatureMatrixFiberFiveCenteredKernel_measure_Ici_le
      hn e i j hε)

/-- The initialized complete-row centered five-mode entry has the lower
Hoeffding tail obtained by integrating its conditional product kernel. -/
theorem initializationOuterFeatureMatrixFiberFiveCenteredDeviation_measure_Iic_neg_le
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
        (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
          i j ≤ -ε} ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  let _ : IsMarkovKernel
      (initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel n r i j) :=
    initializationOuterFeatureMatrixFiberFiveCenteredDeviationConditionalKernel_isMarkovKernel
      n r i j
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    ((fun z ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
      (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) i j) ⁻¹'
      Set.Iic (-ε)) ≤ _
  exact HasCondDistrib.measure_preimage_le_of_forall
    (initialization_outerFeatureMatrixFiberFiveCenteredDeviation_hasCondDistrib n r i j)
    measurableSet_Iic
    (fun e ↦ initializationOuterFeatureMatrixFiberFiveCenteredKernel_measure_Iic_neg_le
      hn e i j hε)

end

end MMNNTrain
