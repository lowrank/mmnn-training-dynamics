import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegration
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorKernelUniformTail

/-!
The conditional one-row hidden-Taylor tail is integrated over the measurable
unit-frequency support of the randomized uniform fixed block.  This is still
one row and one order: it neither removes the support intersection nor takes
a finite union over rows or orders.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Under the initialization law, the simultaneous event that the uniform
fixed block has unit-bounded inner frequencies and one positive-order hidden
Taylor row exceeds `ε` has the stated integrated Gaussian bound. -/
theorem initialization_uniformFixedBlockHiddenTaylorLinearFunctional_absTail_inter_unitEvent_le
    (n r : ℕ) (i : Fin r) (m : ℕ) (hn : n ≠ 0) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationUniformFixedBlock n r z ∈
          uniformFixedBlockInnerFrequencyUnitEvent n ∧
        ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) *
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationUniformFixedBlock n r))
          (uniformFixedBlockInnerFrequencyUnitEvent n) := by
  letI : IsFiniteKernel (uniformFixedBlockHiddenTaylorConditionalKernel n r i m) := by
    unfold uniformFixedBlockHiddenTaylorConditionalKernel
    infer_instance
  apply HasCondDistrib.measure_inter_preimage_le_mul
    (initialization_uniformFixedBlockHiddenTaylorLinearFunctional_hasCondDistrib_kernel n r i m)
    (measurableSet_uniformFixedBlockInnerFrequencyUnitEvent n)
    (measurableSet_le measurable_const continuous_abs.measurable)
  intro u hu
  have htail :=
    uniformFixedBlockHiddenTaylorConditionalKernel_absTail_measure_le_four_pow_div_three
      n r i m u hn hm hu hε
  have hkernel_ne_top :
      uniformFixedBlockHiddenTaylorConditionalKernel n r i m u {x | ε ≤ |x|} ≠ ∞ := by
    rw [uniformFixedBlockHiddenTaylorConditionalKernel_apply]
    exact measure_ne_top _ _
  calc
    uniformFixedBlockHiddenTaylorConditionalKernel n r i m u {x | ε ≤ |x|} =
        ENNReal.ofReal
          ((uniformFixedBlockHiddenTaylorConditionalKernel n r i m u).real {x | ε ≤ |x|}) := by
      rw [Measure.real]
      exact (ENNReal.ofReal_toReal hkernel_ne_top).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) :=
      ENNReal.ofReal_le_ofReal htail

end

end MMNNTrain
