import MMNNTrain.Model.Initialization.InitializationAllFrequencySupport
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSupport

/-!
The simultaneous compact support event for every uniformly initialized fixed
block.  It deliberately contains no Gaussian trainable coordinates.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite event that every compactly initialized fixed coordinate lies
in its defining interval. -/
def allUniformFixedBlockEvent (n r : ℕ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | (∀ j : Fin n, z (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ j : Fin n, z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∀ k : Fin n, z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi}

/-- The corresponding compact support set for decoded fixed parameters. -/
def compactUniformFixedBlock (n r : ℕ) : Set (FixedParameters n r) :=
  {fixed | (∀ j : Fin n, fixed.innerFrequency j ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ j : Fin n, fixed.innerPhase j ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∀ k : Fin n, fixed.outerBias k ∈ Set.Icc (-Real.pi) Real.pi}

/-- All compactly distributed fixed coordinates simultaneously lie in their
support intervals almost everywhere for the actual finite product law. -/
theorem ae_mem_allUniformFixedBlockEvent (n r : ℕ) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      z ∈ allUniformFixedBlockEvent n r := by
  change ∀ᵐ z ∂(initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)),
    (∀ j : Fin n, z (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin n, z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : Fin n, z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi
  have hphase : ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      ∀ j : Fin n, z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    exact ae_mem_unitInterval_initialization_innerPhase n r j
  have houterBias : ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      ∀ k : Fin n, z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi := by
    rw [ae_all_iff]
    intro k
    exact ae_mem_fullPeriod_initialization_outerBias n r k
  filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r, hphase, houterBias]
      with z hfrequency hphase houterBias
  exact ⟨fun j => abs_le.mp (hfrequency j), hphase, houterBias⟩

/-- Decoding a sample in the simultaneous compact event gives fixed
parameters in the corresponding compact support set. -/
theorem decodeInitialization_fixed_mem_compactUniformFixedBlock_of_mem_allUniformFixedBlockEvent
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ allUniformFixedBlockEvent n r) :
    (decodeInitialization z).1 ∈ compactUniformFixedBlock n r := by
  change (∀ j : Fin n, z (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin n, z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k : Fin n, z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi) at hz
  change (∀ j : Fin n, (decodeInitialization z).1.innerFrequency j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin n, (decodeInitialization z).1.innerPhase j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k : Fin n, (decodeInitialization z).1.outerBias k ∈ Set.Icc (-Real.pi) Real.pi)
  simpa only [decodeInitialization_innerFrequency, decodeInitialization_innerPhase,
    decodeInitialization_outerBias] using hz

end

end MMNNTrain
