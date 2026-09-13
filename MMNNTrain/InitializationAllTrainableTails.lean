import MMNNTrain.InitializationAllOutputAmplitudeTails
import MMNNTrain.InitializationTrainableTails

/-!
Finite bookkeeping for the entire trainable initialization block, with a
separate threshold for output amplitudes and for the other trainable entries.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The event that an output amplitude exceeds `A`, or one of the output
bias, hidden biases, or hidden weights exceeds `H`. -/
def allTrainableAbsTailEvent (n r : ℕ) (A H : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  allOutputAmplitudeAbsTailEvent n r A ∪ remainingTrainableAbsTailEvent n r H

/-- Exact coordinatewise membership in the two-threshold trainable tail
event.  Fixed outer weights are intentionally absent. -/
theorem mem_allTrainableAbsTailEvent_iff (n r : ℕ) (A H : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ allTrainableAbsTailEvent n r A H ↔
      (∃ k : Fin n, A ≤ |z (.outputAmplitude k)|) ∨
      H ≤ |z (.outputBias : InitializationCoordinate n r)| ∨
      (∃ i : Fin r, H ≤ |z (.hiddenBias i)|) ∨
      ∃ i : Fin r, ∃ j : Fin n, H ≤ |z (.hiddenWeight i j)| := by
  simp only [allTrainableAbsTailEvent, Set.mem_union,
    mem_allOutputAmplitudeAbsTailEvent_iff,
    mem_remainingTrainableAbsTailEvent_iff]

/-- The exact sum of the established finite output-amplitude and remaining
trainable-block tail bounds. -/
theorem initialization_allTrainable_absTail_measure_le
    (n r : ℕ) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allTrainableAbsTailEvent n r A H) ≤
      (∑ _k : Fin n,
        2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
      (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
  rw [allTrainableAbsTailEvent]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (allOutputAmplitudeAbsTailEvent n r A ∪ remainingTrainableAbsTailEvent n r H) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (allOutputAmplitudeAbsTailEvent n r A) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (remainingTrainableAbsTailEvent n r H) :=
      measureReal_union_le _ _
    _ ≤ (∑ _k : Fin n,
        2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
          (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          ∑ _i : Fin r, ∑ _j : Fin n,
            2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
      gcongr
      · exact initialization_allOutputAmplitude_absTail_measure_le n r hA
      · exact initialization_remainingTrainable_absTail_measure_le n r hH

end

end MMNNTrain
