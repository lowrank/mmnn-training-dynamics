import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorUniformVarianceTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorConditionalTailTransport

/-!
The explicit one-row conditional kernel tail on the measurable unit-frequency
support set of a uniform fixed block.  This is deliberately only one order
and one row: no integration over the fixed block, finite union, circle, or
outer-layer step occurs here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The measurable unit-frequency support subset of a uniform fixed block. -/
def uniformFixedBlockInnerFrequencyUnitEvent (n : ℕ) : Set (UniformFixedBlock n) :=
  {u | ∀ j : Fin n, |u.1 j| ≤ 1}

/-- The unit-frequency support subset of a uniform fixed block is measurable. -/
theorem measurableSet_uniformFixedBlockInnerFrequencyUnitEvent (n : ℕ) :
    MeasurableSet (uniformFixedBlockInnerFrequencyUnitEvent n) := by
  change MeasurableSet {u : UniformFixedBlock n | ∀ j : Fin n, |u.1 j| ≤ 1}
  rw [show {u : UniformFixedBlock n | ∀ j : Fin n, |u.1 j| ≤ 1} =
      ⋂ j : Fin n, {u | |u.1 j| ≤ 1} by
    ext u
    simp]
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pi_apply j).comp measurable_fst))
    measurable_const

/-- On the unit-frequency support, the explicit conditional kernel of one
positive-order hidden Taylor row has the uniform variance-envelope tail. -/
theorem uniformFixedBlockHiddenTaylorConditionalKernel_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (i : Fin r) (m : ℕ) (u : UniformFixedBlock n)
    (hn : n ≠ 0) (hm : 0 < m)
    (hu : u ∈ uniformFixedBlockInnerFrequencyUnitEvent n)
    {ε : ℝ} (hε : 0 < ε) :
    (uniformFixedBlockHiddenTaylorConditionalKernel n r i m u).real
      {x | ε ≤ |x|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) := by
  rw [uniformFixedBlockHiddenTaylorConditionalKernel_apply]
  rw [map_measureReal_apply]
  · rw [show (fun z : InitializationCoordinate n r → ℝ =>
        uniformFixedBlockHiddenTaylorLinearFunctional n r u
          (initializationHiddenWeightRowVector n r i z) m) ⁻¹' {x | ε ≤ |x|} =
        {z | ε ≤ |iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate
            (fixedParametersOfUniformFixedBlock (r := r) u)
            (decodeInitialization z).2 i)) (Icc 0 1) 0|} by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      unfold uniformFixedBlockHiddenTaylorLinearFunctional
        initializationHiddenWeightRowVector
      rw [iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_linearPart
        (fixedParametersOfUniformFixedBlock (r := r) u)
        (decodeInitialization z).2 i m hm]
      unfold sourceRescaledHiddenTaylorLinearPart
      have hsum :
          (∑ j, (decodeInitialization z).2.hiddenWeight i j *
            sourceRescaledInnerTaylorLinearCoefficient
              (fixedParametersOfUniformFixedBlock (r := r) u) m j) =
            ∑ j, z (.hiddenWeight i j) *
              sourceRescaledInnerTaylorLinearCoefficient
                (fixedParametersOfUniformFixedBlock (r := r) u) m j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [decodeInitialization_hiddenWeight]
      rw [hsum]]
    apply initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_le_four_pow_div_three
      (fixedParametersOfUniformFixedBlock (r := r) u) i m hm hn
    · simpa [uniformFixedBlockInnerFrequencyUnitEvent,
        fixedParametersOfUniformFixedBlock] using hu
    · exact hε
  · exact
      (measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r m).comp
        (measurable_const.prodMk
          (measurable_pi_lambda _ fun j => measurable_pi_apply _))
  · exact measurableSet_le measurable_const continuous_abs.measurable

end

end MMNNTrain
