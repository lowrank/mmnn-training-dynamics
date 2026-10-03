import MMNNTrain.Initialization.ProbabilityBounds.InitializationLossBounds
import MMNNTrain.Initialization.EntryEvent.InitializationAllOutputAmplitudeTails
import MMNNTrain.Initialization.EntryEvent.InitializationTrainableTails

/-!
The finite entry event controlling exactly the two output parameter blocks.
It converts the actual initialization tails into the deterministic
entry-loss envelope, without making a statement about subsequent training.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- The bad event that either the output bias exceeds `B` or some output
amplitude exceeds `A` in absolute value. -/
def outputBlockBadEvent (n r : ℕ) (B A : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  outputBiasAbsTailEvent n r B ∪ allOutputAmplitudeAbsTailEvent n r A

/-- The good entry event for the initialized output blocks. -/
def outputBlockGoodEvent (n r : ℕ) (B A : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (outputBlockBadEvent n r B A)ᶜ

private theorem measurableSet_abs_coordinate_tail
    (n r : ℕ) (tag : InitializationCoordinate n r) (ε : ℝ) :
    MeasurableSet {z : InitializationCoordinate n r → ℝ | ε ≤ |z tag|} := by
  change MeasurableSet ((fun z : InitializationCoordinate n r → ℝ => |z tag|) ⁻¹'
    Set.Ici ε)
  have hnorm : Measurable (fun z : InitializationCoordinate n r → ℝ => ‖z tag‖) :=
    (measurable_pi_apply tag).norm
  have hIci : MeasurableSet (Set.Ici ε : Set ℝ) := measurableSet_Ici
  convert hIci.preimage hnorm using 1
  ext z
  simp only [Set.mem_preimage, Real.norm_eq_abs]

/-- The output-bias tail event is measurable. -/
theorem measurableSet_outputBiasAbsTailEvent (n r : ℕ) (B : ℝ) :
    MeasurableSet (outputBiasAbsTailEvent n r B) := by
  simpa only [outputBiasAbsTailEvent] using
    measurableSet_abs_coordinate_tail n r .outputBias B

/-- Each output-amplitude tail event is measurable. -/
theorem measurableSet_outputAmplitudeAbsTailEvent
    (n r : ℕ) (k : Fin n) (A : ℝ) :
    MeasurableSet (outputAmplitudeAbsTailEvent n r k A) := by
  simpa only [outputAmplitudeAbsTailEvent] using
    measurableSet_abs_coordinate_tail n r (.outputAmplitude k) A

/-- The finite output-amplitude maximum-tail event is measurable. -/
theorem measurableSet_allOutputAmplitudeAbsTailEvent (n r : ℕ) (A : ℝ) :
    MeasurableSet (allOutputAmplitudeAbsTailEvent n r A) := by
  rw [allOutputAmplitudeAbsTailEvent]
  exact MeasurableSet.iUnion fun k =>
    measurableSet_outputAmplitudeAbsTailEvent n r k A

/-- The bad output-block event is measurable. -/
theorem measurableSet_outputBlockBadEvent (n r : ℕ) (B A : ℝ) :
    MeasurableSet (outputBlockBadEvent n r B A) := by
  exact (measurableSet_outputBiasAbsTailEvent n r B).union
    (measurableSet_allOutputAmplitudeAbsTailEvent n r A)

/-- Finite tail bound for failure of the output-block entry event. -/
theorem initialization_outputBlock_bad_measure_le
    (n r : ℕ) {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outputBlockBadEvent n r B A) ≤
      2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
      ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ))) := by
  rw [outputBlockBadEvent]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (outputBiasAbsTailEvent n r B ∪ allOutputAmplitudeAbsTailEvent n r A) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (outputBiasAbsTailEvent n r B) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (allOutputAmplitudeAbsTailEvent n r A) :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
        ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ))) := by
      gcongr
      · exact initialization_outputBias_absTail_measure_le n r hB
      · exact initialization_allOutputAmplitude_absTail_measure_le n r hA

/-- On the good event, decoding obeys the prescribed output-block bounds. -/
theorem outputBlockGoodEvent_decoded_bounds
    (n r : ℕ) (B A : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ outputBlockGoodEvent n r B A) :
    |(decodeInitialization z).2.outputBias| ≤ B ∧
      ∀ k, |(decodeInitialization z).2.outputAmplitude k| ≤ A := by
  have hzBad : z ∉ outputBiasAbsTailEvent n r B ∪
      allOutputAmplitudeAbsTailEvent n r A := by
    simpa only [outputBlockGoodEvent, outputBlockBadEvent, Set.mem_compl_iff] using hz
  constructor
  · rw [decodeInitialization_outputBias]
    apply le_of_lt
    apply lt_of_not_ge
    intro h
    apply hzBad
    apply Set.mem_union_left
    exact h
  · intro k
    rw [decodeInitialization_outputAmplitude]
    apply le_of_lt
    apply lt_of_not_ge
    intro h
    apply hzBad
    apply Set.mem_union_right
    exact (mem_allOutputAmplitudeAbsTailEvent_iff n r A z).2 ⟨k, h⟩

/-- The deterministic entry-loss envelope holds after decoding any point of
the output-block good event. -/
theorem outputBlockGoodEvent_populationLoss_le
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ outputBlockGoodEvent n r B A) :
    populationLoss fixed (decodeInitialization z).2 target.eval ≤
      (1 / 2 : ℝ) * (B + (n : ℝ) * A + target.coefficientSum) ^ 2 := by
  exact populationLoss_trig_le_entry_envelope_sq fixed (decodeInitialization z).2 target B A hB hA
    (outputBlockGoodEvent_decoded_bounds n r B A z hz).1
    (outputBlockGoodEvent_decoded_bounds n r B A z hz).2

/-- The good event has probability at least one minus the proved finite
output-block bad-event bound. -/
theorem initialization_outputBlock_good_measure_lower_bound
    (n r : ℕ) {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) :
    1 - (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
      ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (outputBlockGoodEvent n r B A) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hBad := initialization_outputBlock_bad_measure_le n r hB hA
  have hComplement : μ.real (outputBlockBadEvent n r B A) +
      μ.real (outputBlockGoodEvent n r B A) = 1 := by
    simpa only [μ, outputBlockGoodEvent] using
      probReal_add_probReal_compl (measurableSet_outputBlockBadEvent n r B A)
  change 1 - _ ≤ μ.real (outputBlockGoodEvent n r B A)
  calc
    1 - (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
      ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) ≤
        1 - μ.real (outputBlockBadEvent n r B A) := by
      exact sub_le_sub_left hBad 1
    _ = μ.real (outputBlockGoodEvent n r B A) := by linarith

end

end MMNNTrain
