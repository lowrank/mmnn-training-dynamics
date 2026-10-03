import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSupport

/-!
The simultaneous unit-frequency support event for the finite MMNN
initialization product law.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- All inner-frequency coordinates of an initialization sample lie in the
unit interval. -/
def allInnerFrequencyUnitEvent (n r : ℕ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ j : Fin n, |z (.innerFrequency j)| ≤ 1}

/-- The finite conjunction of the coordinate unit-support events holds almost
everywhere for the actual initialization product measure. -/
theorem ae_mem_allInnerFrequencyUnitEvent (n r : ℕ) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      z ∈ allInnerFrequencyUnitEvent n r := by
  change ∀ᵐ z ∂(initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)),
    ∀ j : Fin n, |z (.innerFrequency j)| ≤ 1
  rw [ae_all_iff]
  intro j
  filter_upwards [ae_mem_unitInterval_initialization_innerFrequency n r j] with z hz
  exact abs_le.2 hz

/-- On the simultaneous support event, decoding preserves the unit bound on
every fixed inner frequency. -/
theorem decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ allInnerFrequencyUnitEvent n r) :
    ∀ j : Fin n, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
  change ∀ j : Fin n, |z (.innerFrequency j)| ≤ 1 at hz
  simpa only [decodeInitialization_innerFrequency] using hz

end

end MMNNTrain
