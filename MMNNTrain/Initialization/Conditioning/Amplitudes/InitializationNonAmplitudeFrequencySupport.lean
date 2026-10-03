import MMNNTrain.Model.Initialization.InitializationAllFrequencySupport
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeEnergy
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeLiftMeasurable
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEvent

/-!
The simultaneous unit inner-frequency support event, expressed on the complete
non-amplitude environment.  This is an almost-sure environment-only event, so
it can be used in a conditional amplitude argument without an extra charge.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The canonical lift of a non-amplitude environment has unit inner
frequencies. -/
def nonAmplitudeEnvironmentInnerFrequencyUnitEvent (n r : ℕ) :
    Set (NonAmplitudeEnvironment n r) :=
  (nonAmplitudeEnvironmentLift n r) ⁻¹' allInnerFrequencyUnitEvent n r

/-- The non-amplitude unit-frequency event is Borel. -/
theorem measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent (n r : ℕ) :
    MeasurableSet (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r) := by
  unfold nonAmplitudeEnvironmentInnerFrequencyUnitEvent
  exact (measurableSet_allInnerFrequencyUnitEvent n r).preimage
    (measurable_nonAmplitudeEnvironmentLift n r)

/-- Pulling the environment-only unit-frequency event back to a raw sample
recovers exactly the original simultaneous support event. -/
theorem mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    nonAmplitudeEnvironmentTuple n r z ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r ↔
      z ∈ allInnerFrequencyUnitEvent n r := by
  change (∀ j : Fin n,
      |(nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))
        (.innerFrequency j)| ≤ 1) ↔
    ∀ j : Fin n, |z (.innerFrequency j)| ≤ 1
  constructor
  · intro h j
    have hcoordinate :
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))
          (.innerFrequency j) = z (.innerFrequency j) :=
      nonAmplitudeEnvironmentLift_agreesOnNonAmplitudeCoordinates
        (nonAmplitudeEnvironmentTuple n r z) z rfl (.innerFrequency j) (by intro k; simp)
    rw [← hcoordinate]
    exact h j
  · intro h j
    have hcoordinate :
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))
          (.innerFrequency j) = z (.innerFrequency j) :=
      nonAmplitudeEnvironmentLift_agreesOnNonAmplitudeCoordinates
        (nonAmplitudeEnvironmentTuple n r z) z rfl (.innerFrequency j) (by intro k; simp)
    rw [hcoordinate]
    exact h j

/-- The conditional environment law is supported on the unit-frequency event. -/
theorem measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero (n r : ℕ) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)ᶜ = 0 := by
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  rw [Measure.map_apply hEnvironment
    (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r).compl]
  have hae : ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      z ∈ (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r) := by
    filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hz
    exact (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mpr hz
  convert ae_iff.mp hae using 1
  congr 1

/-- Unit inner-frequency support gives the compactified chord section its
uniform pointwise bound, with no condition on output amplitudes. -/
theorem abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r) (x y s : ℝ) :
    |nonAmplitudeEnvironmentCompactifiedChordSection n r x y e s| ≤ 1 := by
  have hfrequency : ∀ j : Fin n,
      |(decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1.innerFrequency j| ≤ 1 :=
    decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
      (nonAmplitudeEnvironmentLift n r e) (by
        change nonAmplitudeEnvironmentLift n r e ∈ allInnerFrequencyUnitEvent n r at he
        exact he)
  unfold nonAmplitudeEnvironmentCompactifiedChordSection
  rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y
    (nonAmplitudeEnvironmentLift n r e)]
  exact abs_innerKernelCompactifiedChord_le_one
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 (Nat.pos_of_ne_zero hn)
    hfrequency x y s

end

end MMNNTrain
