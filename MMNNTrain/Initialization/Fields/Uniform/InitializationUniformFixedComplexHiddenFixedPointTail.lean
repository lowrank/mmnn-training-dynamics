import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenFixedPointEnvelopeTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorFixedPointTail

/-!
The pointwise complex hidden-coordinate tail is transported through the
randomized uniform fixed block.  The result remains for one fixed complex
point and one hidden row: it forms no complex net, disk supremum, or
outer-layer estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- The centred complex hidden coordinate, written from a uniform fixed block
and the unchanged Gaussian hidden-weight row. -/
def uniformFixedBlockCenteredComplexHiddenCoordinate (n r : ℕ) (_i : Fin r)
    (ζ : ℂ) (u : UniformFixedBlock n) (row : Fin n → ℝ) : ℂ :=
  ∑ j, (row j : ℂ) * complexInnerFeature
    (fixedParametersOfUniformFixedBlock (r := r) u) j ζ

/-- The pointwise centred complex row functional is jointly measurable in the
uniform fixed block and the Gaussian hidden-weight row. -/
theorem measurable_uniformFixedBlockCenteredComplexHiddenCoordinate
    (n r : ℕ) (i : Fin r) (ζ : ℂ) :
    Measurable (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
      uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ ur.1 ur.2) := by
  unfold uniformFixedBlockCenteredComplexHiddenCoordinate complexInnerFeature
    fixedParametersOfUniformFixedBlock
  apply Finset.measurable_sum
  intro j _
  change Measurable (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
    (ur.2 j : ℂ) * Complex.sin ((ur.1.1 j : ℂ) * ζ + (ur.1.2.1 j : ℂ)))
  refine (Complex.measurable_ofReal.comp
    ((measurable_pi_apply j).comp measurable_snd)).mul ?_
  exact Complex.measurable_sin.comp
    ((Complex.measurable_ofReal.comp
      ((measurable_pi_apply j).comp measurable_fst.fst)).mul measurable_const |>.add
      (Complex.measurable_ofReal.comp
        ((measurable_pi_apply j).comp measurable_fst.snd.fst)))

/-- The conditional law kernel of the centred complex hidden coordinate over
the uniform fixed block. -/
def uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel
    (n r : ℕ) (i : Fin r) (ζ : ℂ) : Kernel (UniformFixedBlock n) ℂ :=
  ((Kernel.id ×ₖ Kernel.const (UniformFixedBlock n)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationHiddenWeightRowVector n r i))).map
    (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
      uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ ur.1 ur.2))

/-- Evaluating the conditional kernel fixes the uniform fixed block and
pushes forward only the Gaussian hidden-weight row. -/
theorem uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel_apply
    (n r : ℕ) (i : Fin r) (ζ : ℂ) (u : UniformFixedBlock n) :
    uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel n r i ζ u =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ u
          (initializationHiddenWeightRowVector n r i z)) := by
  unfold uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel
  rw [Kernel.map_apply _
    (measurable_uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun a : Fin n → ℝ => (u, a)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
  have hrow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ fun j => measurable_pi_apply _
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) hrow]
  rfl

/-- The randomized centred complex hidden coordinate has the displayed
conditional law over the uniform fixed block. -/
theorem initialization_uniformFixedBlockCenteredComplexHiddenCoordinate_hasCondDistrib
    (n r : ℕ) (i : Fin r) (ζ : ℂ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z))
      (initializationUniformFixedBlock n r)
      (uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel n r i ζ)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_hiddenWeightRowVector_indepFun_uniformFixedBlock n r i)
    (measurable_initializationUniformFixedBlock n r)
    (by
      unfold initializationHiddenWeightRowVector
      exact measurable_pi_lambda _ (fun j => measurable_pi_apply _))
    (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
      uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ ur.1 ur.2)
    (measurable_uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ)

/-- On unit-frequency support, the conditional complex row tail has the disk
variance proxy at one deterministic point. -/
theorem uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel_norm_tail_measure_le
    (n r : ℕ) (i : Fin r) (ζ : ℂ) (u : UniformFixedBlock n) (hn : n ≠ 0)
    {R : ℝ} (hζ : ‖ζ‖ ≤ R)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hu : u ∈ uniformFixedBlockInnerFrequencyUnitEvent n) :
    (uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel n r i ζ u).real
      {x | ε ≤ ‖x‖} ≤
      4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))) := by
  rw [uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel_apply]
  rw [map_measureReal_apply]
  · rw [show (fun z : InitializationCoordinate n r → ℝ =>
        uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ u
          (initializationHiddenWeightRowVector n r i z)) ⁻¹' {x | ε ≤ ‖x‖} =
        {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
          (fixedParametersOfUniformFixedBlock (r := r) u) i ζ z‖} by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      unfold uniformFixedBlockCenteredComplexHiddenCoordinate
        initializationHiddenWeightRowVector
      rw [initializationCenteredComplexHiddenCoordinate_eq_sum]]
    apply initialization_centeredComplexHiddenCoordinate_norm_tail_measure_le_exp_two_mul_div_three
      (fixedParametersOfUniformFixedBlock (r := r) u) i ζ hn (by positivity) hζ
    · simpa [uniformFixedBlockInnerFrequencyUnitEvent,
        fixedParametersOfUniformFixedBlock] using hu
    · exact hε
  · exact
      (measurable_uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ).comp
        (measurable_const.prodMk
          (measurable_pi_lambda _ fun j => measurable_pi_apply _))
  · exact measurableSet_le measurable_const continuous_norm.measurable

/-- Integrating the pointwise complex tail over the unit-frequency support
event gives the corresponding joint initialization estimate. -/
theorem initialization_uniformFixedBlockCenteredComplexHiddenCoordinate_norm_tail_inter_unitEvent_le
    (n r : ℕ) (i : Fin r) (ζ : ℂ) (hn : n ≠ 0) {R : ℝ} (hζ : ‖ζ‖ ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationUniformFixedBlock n r z ∈
          uniformFixedBlockInnerFrequencyUnitEvent n ∧
        ε ≤ ‖uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z)‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) *
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationUniformFixedBlock n r))
          (uniformFixedBlockInnerFrequencyUnitEvent n) := by
  letI : IsFiniteKernel
      (uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel n r i ζ) := by
    unfold uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel
    infer_instance
  apply HasCondDistrib.measure_inter_preimage_le_mul
    (initialization_uniformFixedBlockCenteredComplexHiddenCoordinate_hasCondDistrib
      n r i ζ)
    (measurableSet_uniformFixedBlockInnerFrequencyUnitEvent n)
    (measurableSet_le measurable_const continuous_norm.measurable)
  intro u hu
  have htail :=
    uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel_norm_tail_measure_le
      n r i ζ u hn hζ hε.le hu
  have hkernel_ne_top :
      uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel n r i ζ u
        {x | ε ≤ ‖x‖} ≠ ∞ := by
    rw [uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel_apply]
    exact measure_ne_top _ _
  calc
    uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel n r i ζ u
        {x | ε ≤ ‖x‖} =
        ENNReal.ofReal
          ((uniformFixedBlockCenteredComplexHiddenCoordinateConditionalKernel n r i ζ u).real
            {x | ε ≤ ‖x‖}) := by
      rw [Measure.real]
      exact (ENNReal.ofReal_toReal hkernel_ne_top).symm
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) :=
      ENNReal.ofReal_le_ofReal htail

/-- At one deterministic complex point, the randomized uniform fixed block
has the unconditional centred complex hidden-coordinate tail with its disk
variance proxy. -/
theorem initialization_uniformFixedBlockCenteredComplexHiddenCoordinate_norm_tail_measure_le
    (n r : ℕ) (i : Fin r) (ζ : ℂ) (hn : n ≠ 0) {R : ℝ} (hζ : ‖ζ‖ ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ ‖uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z)‖} ≤
      4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))) := by
  letI : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationUniformFixedBlock n r)) :=
    Measure.isProbabilityMeasure_map
      (measurable_initializationUniformFixedBlock n r).aemeasurable
  have hsupport := ae_mem_initializationUniformFixedBlockInnerFrequencyUnitEvent n r
  have hinter :=
    initialization_uniformFixedBlockCenteredComplexHiddenCoordinate_norm_tail_inter_unitEvent_le
      n r i ζ hn hζ hε
  have heq :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | initializationUniformFixedBlock n r z ∈
            uniformFixedBlockInnerFrequencyUnitEvent n ∧
          ε ≤ ‖uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
            (initializationUniformFixedBlock n r z)
            (initializationHiddenWeightRowVector n r i z)‖} =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ε ≤ ‖uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z)‖} := by
    change
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ({z | initializationUniformFixedBlock n r z ∈
              uniformFixedBlockInnerFrequencyUnitEvent n} ∩
            {z | ε ≤ ‖uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
              (initializationUniformFixedBlock n r z)
              (initializationHiddenWeightRowVector n r i z)‖}) = _
    exact Measure.measure_inter_eq_of_ae hsupport
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ ‖uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z)‖} =
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | initializationUniformFixedBlock n r z ∈
              uniformFixedBlockInnerFrequencyUnitEvent n ∧
            ε ≤ ‖uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
              (initializationUniformFixedBlock n r z)
              (initializationHiddenWeightRowVector n r i z)‖} := by
      exact congrArg (fun q : ENNReal => q.toReal) heq.symm
    _ ≤ (ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) *
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (initializationUniformFixedBlock n r))
            (uniformFixedBlockInnerFrequencyUnitEvent n)).toReal := by
      apply ENNReal.toReal_mono
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      · exact hinter
    _ ≤ (ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) * 1).toReal := by
      apply ENNReal.toReal_mono
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.one_ne_top
      · gcongr
        exact prob_le_one
    _ = 4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      simp

/-- The row functional written from the randomized uniform fixed block is the
actual centred initialized complex hidden coordinate. -/
theorem initialization_centeredComplexHiddenCoordinate_eq_uniformFixedBlockRow
    (n r : ℕ) (i : Fin r) (ζ : ℂ) (z : InitializationCoordinate n r → ℝ) :
    initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ z =
      uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z) := by
  rw [initializationCenteredComplexHiddenCoordinate_eq_sum]
  unfold uniformFixedBlockCenteredComplexHiddenCoordinate
    initializationUniformFixedBlock initializationHiddenWeightRowVector
    fixedParametersOfUniformFixedBlock complexInnerFeature
  apply Finset.sum_congr rfl
  intro j _
  rw [decodeInitialization_innerFrequency, decodeInitialization_innerPhase]

/-- The actual centred initialized complex hidden coordinate at one fixed
complex point has the unconditional disk-envelope Gaussian tail. -/
theorem initialization_centeredComplexHiddenCoordinate_unconditional_norm_tail_measure_le
    (n r : ℕ) (i : Fin r) (ζ : ℂ) (hn : n ≠ 0) {R : ℝ} (hζ : ‖ζ‖ ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
        (decodeInitialization z).1 i ζ z‖} ≤
      4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))) := by
  rw [show {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
      (decodeInitialization z).1 i ζ z‖} =
      {z | ε ≤ ‖uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z)‖} by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [initialization_centeredComplexHiddenCoordinate_eq_uniformFixedBlockRow
      n r i ζ z]]
  exact initialization_uniformFixedBlockCenteredComplexHiddenCoordinate_norm_tail_measure_le
    n r i ζ hn hζ hε

end

end MMNNTrain
