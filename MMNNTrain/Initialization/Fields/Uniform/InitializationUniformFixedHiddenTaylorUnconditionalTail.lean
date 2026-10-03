import MMNNTrain.Model.Initialization.InitializationAllFrequencySupport
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorIntegratedTail

/-!
The one-row, fixed-order hidden Taylor tail no longer needs to be intersected
with the uniform fixed-block frequency-support event: that event holds almost
everywhere under the initialization law. This remains a one-row, one-order
bound, with no finite union, circle, or outer-layer step.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The randomized uniform fixed block has unit-bounded inner frequencies
almost everywhere under the initialization product law. -/
theorem ae_mem_initializationUniformFixedBlockInnerFrequencyUnitEvent
    (n r : ℕ) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      initializationUniformFixedBlock n r z ∈
        uniformFixedBlockInnerFrequencyUnitEvent n := by
  filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hz
  change ∀ j : Fin n, |z (.innerFrequency j)| ≤ 1
  exact hz

/-- Under the initialization law, one positive-order hidden Taylor row has
the unconditional variance-envelope Gaussian tail. -/
theorem initialization_uniformFixedBlockHiddenTaylorLinearFunctional_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (i : Fin r) (m : ℕ) (hn : n ≠ 0) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z) m|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) := by
  letI : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationUniformFixedBlock n r)) :=
    Measure.isProbabilityMeasure_map
      (measurable_initializationUniformFixedBlock n r).aemeasurable
  have hsupport := ae_mem_initializationUniformFixedBlockInnerFrequencyUnitEvent n r
  have hinter :=
    initialization_uniformFixedBlockHiddenTaylorLinearFunctional_absTail_inter_unitEvent_le
      n r i m hn hm hε
  have heq :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | initializationUniformFixedBlock n r z ∈
            uniformFixedBlockInnerFrequencyUnitEvent n ∧
          ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
            (initializationUniformFixedBlock n r z)
            (initializationHiddenWeightRowVector n r i z) m|} =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m|} := by
    change
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ({z | initializationUniformFixedBlock n r z ∈
              uniformFixedBlockInnerFrequencyUnitEvent n} ∩
            {z | ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
              (initializationUniformFixedBlock n r z)
              (initializationHiddenWeightRowVector n r i z) m|}) = _
    exact Measure.measure_inter_eq_of_ae hsupport
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m|} =
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | initializationUniformFixedBlock n r z ∈
              uniformFixedBlockInnerFrequencyUnitEvent n ∧
            ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
              (initializationUniformFixedBlock n r z)
              (initializationHiddenWeightRowVector n r i z) m|} := heq.symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) *
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (initializationUniformFixedBlock n r))
            (uniformFixedBlockInnerFrequencyUnitEvent n) := hinter
    _ ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) * 1 := by
      gcongr
      exact prob_le_one
    _ = ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) := by
      simp

end

end MMNNTrain
