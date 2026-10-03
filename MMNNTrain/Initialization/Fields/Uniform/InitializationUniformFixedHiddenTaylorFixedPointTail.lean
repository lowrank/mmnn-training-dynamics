import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorFixedPointTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorUnconditionalTail

/-!
An unconditional one-row, one-positive-order hidden derivative tail at one
deterministic source point.  The uniform fixed block is randomized, whereas
the hidden-weight row remains conditionally Gaussian.  This file performs
only that conditional-law transport and its integration over the frequency
support event; it forms neither a source net nor a continuum supremum.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The positive-order hidden Taylor row functional at a deterministic source
point, expressed from the randomized uniform fixed block and one Gaussian
hidden-weight row. -/
def uniformFixedBlockHiddenTaylorAtLinearFunctional (n r : ℕ) (t : ℝ)
    (u : UniformFixedBlock n) (row : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j, row j * sourceRescaledInnerTaylorLinearCoefficientAt
    (fixedParametersOfUniformFixedBlock (r := r) u) m t j

/-- The fixed-point row functional is jointly measurable in its fixed block
and Gaussian row. -/
theorem measurable_uniformFixedBlockHiddenTaylorAtLinearFunctional
    (n r m : ℕ) (t : ℝ) :
    Measurable (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
      uniformFixedBlockHiddenTaylorAtLinearFunctional n r t ur.1 ur.2 m) := by
  unfold uniformFixedBlockHiddenTaylorAtLinearFunctional
  apply Finset.measurable_sum
  intro j _
  change Measurable (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
    ur.2 j * ((2 * ur.1.1 j) ^ m *
      iteratedDeriv m Real.sin
        ((2 * ur.1.1 j) * t + (ur.1.2.1 j - ur.1.1 j))))
  refine ((measurable_pi_apply j).comp measurable_snd).mul ?_
  refine ((measurable_const.mul
    ((measurable_pi_apply j).comp (measurable_fst.fst))).pow_const m).mul ?_
  apply (Real.differentiable_iteratedDeriv_sin m).continuous.measurable.comp
  exact (((measurable_const.mul
    ((measurable_pi_apply j).comp (measurable_fst.fst))).mul measurable_const).add
      (((measurable_pi_apply j).comp (measurable_fst.snd.fst)).sub
        ((measurable_pi_apply j).comp (measurable_fst.fst))))

/-- The conditional law kernel of the fixed-point row functional over the
uniform fixed block. -/
def uniformFixedBlockHiddenTaylorAtConditionalKernel (n r : ℕ) (i : Fin r)
    (m : ℕ) (t : ℝ) : Kernel (UniformFixedBlock n) ℝ :=
  ((Kernel.id ×ₖ Kernel.const (UniformFixedBlock n)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationHiddenWeightRowVector n r i))).map
    (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
      uniformFixedBlockHiddenTaylorAtLinearFunctional n r t ur.1 ur.2 m))

/-- Evaluating the fixed-point conditional kernel fixes the uniform block and
pushes forward only the unchanged hidden-weight-row law. -/
theorem uniformFixedBlockHiddenTaylorAtConditionalKernel_apply
    (n r : ℕ) (i : Fin r) (m : ℕ) (t : ℝ) (u : UniformFixedBlock n) :
    uniformFixedBlockHiddenTaylorAtConditionalKernel n r i m t u =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => uniformFixedBlockHiddenTaylorAtLinearFunctional n r t u
          (initializationHiddenWeightRowVector n r i z) m) := by
  unfold uniformFixedBlockHiddenTaylorAtConditionalKernel
  rw [Kernel.map_apply _
    (measurable_uniformFixedBlockHiddenTaylorAtLinearFunctional n r m t),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun a : Fin n → ℝ => (u, a)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_uniformFixedBlockHiddenTaylorAtLinearFunctional n r m t
  have hrow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ fun j => measurable_pi_apply _
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) hrow]
  rfl

/-- The randomized fixed-point row functional has the displayed conditional
law over the uniform fixed block. -/
theorem initialization_uniformFixedBlockHiddenTaylorAtLinearFunctional_hasCondDistrib
    (n r : ℕ) (i : Fin r) (m : ℕ) (t : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m)
      (initializationUniformFixedBlock n r)
      (uniformFixedBlockHiddenTaylorAtConditionalKernel n r i m t)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_hiddenWeightRowVector_indepFun_uniformFixedBlock n r i)
    (measurable_initializationUniformFixedBlock n r)
    (by
      unfold initializationHiddenWeightRowVector
      exact measurable_pi_lambda _ (fun j => measurable_pi_apply _))
    (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
      uniformFixedBlockHiddenTaylorAtLinearFunctional n r t ur.1 ur.2 m)
    (measurable_uniformFixedBlockHiddenTaylorAtLinearFunctional n r m t)

/-- On the unit-frequency support, the fixed-point conditional kernel obeys
the common `4^m / 3` two-sided Gaussian tail. -/
theorem uniformFixedBlockHiddenTaylorAtConditionalKernel_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (i : Fin r) (m : ℕ) (t : ℝ) (u : UniformFixedBlock n)
    (hn : n ≠ 0) (hm : 0 < m)
    (hu : u ∈ uniformFixedBlockInnerFrequencyUnitEvent n)
    (ht : t ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformFixedBlockHiddenTaylorAtConditionalKernel n r i m t u).real
      {x | ε ≤ |x|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) := by
  rw [uniformFixedBlockHiddenTaylorAtConditionalKernel_apply]
  rw [map_measureReal_apply]
  · rw [show (fun z : InitializationCoordinate n r → ℝ =>
        uniformFixedBlockHiddenTaylorAtLinearFunctional n r t u
          (initializationHiddenWeightRowVector n r i z) m) ⁻¹' {x | ε ≤ |x|} =
        {z | ε ≤ |iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate
            (fixedParametersOfUniformFixedBlock (r := r) u)
            (decodeInitialization z).2 i)) (Icc 0 1) t|} by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      unfold uniformFixedBlockHiddenTaylorAtLinearFunctional
        initializationHiddenWeightRowVector
      rw [iteratedDerivWithin_sourceRescaled_hiddenCoordinate_eq_linearPartAt
        (fixedParametersOfUniformFixedBlock (r := r) u)
        (decodeInitialization z).2 i m hm t ht]
      have hsum :
          (∑ j, z (.hiddenWeight i j) *
            sourceRescaledInnerTaylorLinearCoefficientAt
              (fixedParametersOfUniformFixedBlock (r := r) u) m t j) =
            ∑ j, (decodeInitialization z).2.hiddenWeight i j *
              sourceRescaledInnerTaylorLinearCoefficientAt
                (fixedParametersOfUniformFixedBlock (r := r) u) m t j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [decodeInitialization_hiddenWeight]
      rw [hsum]]
    apply initialization_sourceRescaledHiddenTaylorDerivativeAt_absTail_measure_le_four_pow_div_three
      (fixedParametersOfUniformFixedBlock (r := r) u) i m hm t ht hn
    · simpa [uniformFixedBlockInnerFrequencyUnitEvent,
        fixedParametersOfUniformFixedBlock] using hu
    · exact hε
  · exact
      (measurable_uniformFixedBlockHiddenTaylorAtLinearFunctional n r m t).comp
        (measurable_const.prodMk
          (measurable_pi_lambda _ fun j => measurable_pi_apply _))
  · exact measurableSet_le measurable_const continuous_abs.measurable

/-- Integrating the fixed-point conditional tail over the frequency support
event gives the corresponding joint initialization estimate. -/
theorem initialization_uniformFixedBlockHiddenTaylorAtLinearFunctional_absTail_inter_unitEvent_le
    (n r : ℕ) (i : Fin r) (m : ℕ) (t : ℝ) (hn : n ≠ 0) (hm : 0 < m)
    (ht : t ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationUniformFixedBlock n r z ∈
          uniformFixedBlockInnerFrequencyUnitEvent n ∧
        ε ≤ |uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) *
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationUniformFixedBlock n r))
          (uniformFixedBlockInnerFrequencyUnitEvent n) := by
  letI : IsFiniteKernel
      (uniformFixedBlockHiddenTaylorAtConditionalKernel n r i m t) := by
    unfold uniformFixedBlockHiddenTaylorAtConditionalKernel
    infer_instance
  apply HasCondDistrib.measure_inter_preimage_le_mul
    (initialization_uniformFixedBlockHiddenTaylorAtLinearFunctional_hasCondDistrib
      n r i m t)
    (measurableSet_uniformFixedBlockInnerFrequencyUnitEvent n)
    (measurableSet_le measurable_const continuous_abs.measurable)
  intro u hu
  have htail :=
    uniformFixedBlockHiddenTaylorAtConditionalKernel_absTail_measure_le_four_pow_div_three
      n r i m t u hn hm hu ht hε.le
  have hkernel_ne_top :
      uniformFixedBlockHiddenTaylorAtConditionalKernel n r i m t u {x | ε ≤ |x|} ≠ ∞ := by
    rw [uniformFixedBlockHiddenTaylorAtConditionalKernel_apply]
    exact measure_ne_top _ _
  calc
    uniformFixedBlockHiddenTaylorAtConditionalKernel n r i m t u {x | ε ≤ |x|} =
        ENNReal.ofReal
          ((uniformFixedBlockHiddenTaylorAtConditionalKernel n r i m t u).real
            {x | ε ≤ |x|}) := by
      rw [Measure.real]
      exact (ENNReal.ofReal_toReal hkernel_ne_top).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) :=
      ENNReal.ofReal_le_ofReal htail

/-- At one deterministic point of the source interval, a positive-order
initialized hidden derivative has the unconditional `4^m / 3` Gaussian tail.
The result is one row and one point only; it supplies no source continuum
bound. -/
theorem initialization_uniformFixedBlockHiddenTaylorAtLinearFunctional_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (i : Fin r) (m : ℕ) (t : ℝ) (hn : n ≠ 0) (hm : 0 < m)
    (ht : t ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ε ≤ |uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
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
    initialization_uniformFixedBlockHiddenTaylorAtLinearFunctional_absTail_inter_unitEvent_le
      n r i m t hn hm ht hε
  have heq :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | initializationUniformFixedBlock n r z ∈
            uniformFixedBlockInnerFrequencyUnitEvent n ∧
          ε ≤ |uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
            (initializationUniformFixedBlock n r z)
            (initializationHiddenWeightRowVector n r i z) m|} =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ε ≤ |uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m|} := by
    change
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ({z | initializationUniformFixedBlock n r z ∈
              uniformFixedBlockInnerFrequencyUnitEvent n} ∩
            {z | ε ≤ |uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
              (initializationUniformFixedBlock n r z)
              (initializationHiddenWeightRowVector n r i z) m|}) = _
    exact Measure.measure_inter_eq_of_ae hsupport
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ε ≤ |uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m|} =
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | initializationUniformFixedBlock n r z ∈
              uniformFixedBlockInnerFrequencyUnitEvent n ∧
            ε ≤ |uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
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

/-- The raw initialized fixed-point functional is exactly the actual positive
source-rescaled hidden derivative. -/
theorem initialization_sourceRescaledHiddenTaylorDerivativeAt_eq_uniformFixedBlockRow
    (n r : ℕ) (i : Fin r) (m : ℕ) (hm : 0 < m) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (z : InitializationCoordinate n r → ℝ) :
    iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) t =
      uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z) m := by
  rw [iteratedDerivWithin_sourceRescaled_hiddenCoordinate_eq_linearPartAt
    (decodeInitialization z).1 (decodeInitialization z).2 i m hm t ht]
  unfold uniformFixedBlockHiddenTaylorAtLinearFunctional
    initializationUniformFixedBlock initializationHiddenWeightRowVector
    fixedParametersOfUniformFixedBlock
  apply Finset.sum_congr rfl
  intro j _
  unfold sourceRescaledInnerTaylorLinearCoefficientAt
  rw [decodeInitialization_hiddenWeight, decodeInitialization_innerFrequency,
    decodeInitialization_innerPhase]

/-- The actual initialized positive-order hidden derivative at a deterministic
source point has the unconditional `4^m / 3` Gaussian tail. -/
theorem initialization_sourceRescaledHiddenTaylorDerivativeAt_unconditional_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (i : Fin r) (m : ℕ) (hm : 0 < m) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ε ≤ |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) t|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)))) := by
  rw [show {z | ε ≤ |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) t|} =
      {z | ε ≤ |uniformFixedBlockHiddenTaylorAtLinearFunctional n r t
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z) m|} by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [initialization_sourceRescaledHiddenTaylorDerivativeAt_eq_uniformFixedBlockRow
      n r i m hm t ht z]]
  exact initialization_uniformFixedBlockHiddenTaylorAtLinearFunctional_absTail_measure_le_four_pow_div_three
    n r i m t hn hm ht hε

end

end MMNNTrain
