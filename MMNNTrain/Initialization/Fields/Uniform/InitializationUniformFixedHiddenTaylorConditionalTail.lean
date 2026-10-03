import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorFixedOrderTail
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw

/-!
Conditional transport for one positive-order hidden Taylor coefficient.

The conditioning variable below contains exactly the uniformly initialized
fixed coordinates.  The outer Gaussian fixed matrix is irrelevant to this
one hidden-coordinate coefficient, so it is intentionally not included.
No all-orders or global good-event assertion is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The uniformly initialized part of the fixed block: inner frequencies,
inner phases, and outer biases. -/
abbrev UniformFixedBlock (n : ℕ) :=
  (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- The uniform fixed block extracted from a raw initialization sample. -/
def initializationUniformFixedBlock (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : UniformFixedBlock n :=
  (fun j => z (.innerFrequency j),
    fun j => z (.innerPhase j),
    fun k => z (.outerBias k))

/-- A uniform fixed block supplies the two fields relevant to a positive
order hidden Taylor coefficient; unused fixed fields are set to zero. -/
def fixedParametersOfUniformFixedBlock {n r : ℕ}
    (u : UniformFixedBlock n) : FixedParameters n r where
  innerFrequency := u.1
  innerPhase := u.2.1
  outerWeight := 0
  outerBias := u.2.2

/-- The row-linear positive-order hidden Taylor coefficient expressed directly
from a uniform fixed block. -/
def uniformFixedBlockHiddenTaylorLinearFunctional (n r : ℕ)
    (u : UniformFixedBlock n) (row : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j, row j * sourceRescaledInnerTaylorLinearCoefficient
    (fixedParametersOfUniformFixedBlock (r := r) u) m j

/-- The random uniform fixed block is measurable. -/
theorem measurable_initializationUniformFixedBlock (n r : ℕ) :
    Measurable (initializationUniformFixedBlock n r) := by
  unfold initializationUniformFixedBlock
  exact (measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
    ((measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun k => measurable_pi_apply _))

/-- The finite row-linear functional is jointly measurable in the uniform
fixed block and the Gaussian row. -/
theorem measurable_uniformFixedBlockHiddenTaylorLinearFunctional
    (n r m : ℕ) :
    Measurable (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
      uniformFixedBlockHiddenTaylorLinearFunctional n r ur.1 ur.2 m) := by
  unfold uniformFixedBlockHiddenTaylorLinearFunctional
  apply Finset.measurable_sum
  intro j _
  change Measurable (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
    ur.2 j * ((2 * ur.1.1 j) ^ m *
      iteratedDeriv m Real.sin (ur.1.2.1 j - ur.1.1 j)))
  refine ((measurable_pi_apply j).comp measurable_snd).mul ?_
  refine ((measurable_const.mul
    ((measurable_pi_apply j).comp (measurable_fst.fst))).pow_const m).mul ?_
  apply (Real.differentiable_iteratedDeriv_sin m).continuous.measurable.comp
  exact ((measurable_pi_apply j).comp (measurable_fst.snd.fst)).sub
    ((measurable_pi_apply j).comp (measurable_fst.fst))

/-- The uniform fixed block can be read from the complementary environment of
one hidden-weight row. -/
def uniformFixedBlockFromHiddenWeightRowEnvironment (n r : ℕ) (i : Fin r)
    (e : (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) : UniformFixedBlock n :=
  (fun j => e ⟨.innerFrequency j, by
      simp [initializationHiddenWeightRowCoordinates]⟩,
    fun j => e ⟨.innerPhase j, by
      simp [initializationHiddenWeightRowCoordinates]⟩,
    fun k => e ⟨.outerBias k, by
      simp [initializationHiddenWeightRowCoordinates]⟩)

/-- Reading the uniform block from the complementary row environment is
measurable. -/
theorem measurable_uniformFixedBlockFromHiddenWeightRowEnvironment
    (n r : ℕ) (i : Fin r) :
    Measurable (uniformFixedBlockFromHiddenWeightRowEnvironment n r i) := by
  unfold uniformFixedBlockFromHiddenWeightRowEnvironment
  exact (measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
    ((measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun k => measurable_pi_apply _))

/-- The uniform block extracted from the complementary row environment is the
original randomized uniform fixed block. -/
theorem uniformFixedBlockFromHiddenWeightRowEnvironment_apply
    (n r : ℕ) (i : Fin r) (z : InitializationCoordinate n r → ℝ) :
    uniformFixedBlockFromHiddenWeightRowEnvironment n r i
      (hiddenWeightRowEnvironmentTuple n r i z) =
      initializationUniformFixedBlock n r z := by
  rfl

/-- One hidden-weight row is independent of the randomized uniform fixed
block. -/
theorem initialization_hiddenWeightRowVector_indepFun_uniformFixedBlock
    (n r : ℕ) (i : Fin r) :
    IndepFun (initializationHiddenWeightRowVector n r i)
      (initializationUniformFixedBlock n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_hiddenWeightRowVector_indepFun_environment n r i).comp
    measurable_id (measurable_uniformFixedBlockFromHiddenWeightRowEnvironment n r i)
  refine h.congr (Filter.Eventually.of_forall fun z => rfl)
    (Filter.Eventually.of_forall ?_)
  intro z
  exact uniformFixedBlockFromHiddenWeightRowEnvironment_apply n r i z

/-- Conditional on the randomized uniform fixed block, one hidden-weight row
retains its exact unconditional law. -/
theorem initialization_hiddenWeightRowVector_hasCondDistrib_uniformFixedBlock
    (n r : ℕ) (i : Fin r) :
    HasCondDistrib
      (initializationHiddenWeightRowVector n r i)
      (initializationUniformFixedBlock n r)
      (Kernel.const (UniformFixedBlock n)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationHiddenWeightRowVector n r i)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hUniform : Measurable (initializationUniformFixedBlock n r) :=
    measurable_initializationUniformFixedBlock n r
  have hRow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  refine ⟨(hUniform.prodMk hRow).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z => (initializationUniformFixedBlock n r z,
        initializationHiddenWeightRowVector n r i z)) = _
  rw [Measure.compProd_const]
  exact (initialization_hiddenWeightRowVector_indepFun_uniformFixedBlock n r i).symm.map_prod_eq_prod_map_map hUniform.aemeasurable hRow.aemeasurable

/-- The positive-order hidden Taylor linear functional has its explicit
parameter-dependent conditional law over the uniform fixed block. -/
theorem initialization_uniformFixedBlockHiddenTaylorLinearFunctional_hasCondDistrib
    (n r : ℕ) (i : Fin r) (m : ℕ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        uniformFixedBlockHiddenTaylorLinearFunctional n r
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m)
      (initializationUniformFixedBlock n r)
      ((Kernel.id ×ₖ Kernel.const (UniformFixedBlock n)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationHiddenWeightRowVector n r i))).map
        (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
          uniformFixedBlockHiddenTaylorLinearFunctional n r ur.1 ur.2 m))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_hiddenWeightRowVector_indepFun_uniformFixedBlock n r i)
    (measurable_initializationUniformFixedBlock n r)
    (by
      unfold initializationHiddenWeightRowVector
      exact measurable_pi_lambda _ (fun j => measurable_pi_apply _))
    (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
      uniformFixedBlockHiddenTaylorLinearFunctional n r ur.1 ur.2 m)
    (measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r m)

end

end MMNNTrain
