import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationUniform
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveCenteredKernelTail
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberParametricKernelMarkov

/-!
Unconditional ENNReal tails for one initialized centered five-mode Gram entry.

The result is the direct integration of the uniform product-phase Hoeffding
tail. It remains a one-entry statement and does not supply a population margin
or a simultaneous matrix event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The initialized centered five-mode Gram entry has the upper Hoeffding tail
obtained by integrating its uniform outer-bias conditional kernel. -/
theorem initialization_sourceTrigonometricFiveNormalizedRowCenteredDeviation_measure_Ici_le
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ε ≤ sourceTrigonometricFiveNormalizedRowCenteredDeviation
        (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j} ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  let _ : IsMarkovKernel
      (initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel n r i j) := by
    unfold initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel
    exact initializationOuterBiasFiberParametricConditionalKernel_isMarkovKernel n r
      (fun p ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation p.1 p.2 i j)
      (measurable_uncurry_sourceTrigonometricFiveNormalizedRowCenteredDeviation i j)
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    ((fun z ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation
      (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j) ⁻¹'
      Set.Ici ε) ≤ _
  exact HasCondDistrib.measure_preimage_le_of_forall
    (initialization_sourceTrigonometricFiveNormalizedRowCenteredDeviation_hasCondDistrib n r i j)
    measurableSet_Ici
    (fun e ↦ initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel_measure_Ici_le
      hn e i j hε)

/-- The initialized centered five-mode Gram entry has the lower Hoeffding tail
obtained by integrating its uniform outer-bias conditional kernel. -/
theorem initialization_sourceTrigonometricFiveNormalizedRowCenteredDeviation_measure_Iic_neg_le
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | sourceTrigonometricFiveNormalizedRowCenteredDeviation
        (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j ≤ -ε} ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) := by
  let _ : IsMarkovKernel
      (initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel n r i j) := by
    unfold initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel
    exact initializationOuterBiasFiberParametricConditionalKernel_isMarkovKernel n r
      (fun p ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation p.1 p.2 i j)
      (measurable_uncurry_sourceTrigonometricFiveNormalizedRowCenteredDeviation i j)
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    ((fun z ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation
      (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j) ⁻¹'
      Set.Iic (-ε)) ≤ _
  exact HasCondDistrib.measure_preimage_le_of_forall
    (initialization_sourceTrigonometricFiveNormalizedRowCenteredDeviation_hasCondDistrib n r i j)
    measurableSet_Iic
    (fun e ↦ initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel_measure_Iic_neg_le
      hn e i j hε)

end

end MMNNTrain
