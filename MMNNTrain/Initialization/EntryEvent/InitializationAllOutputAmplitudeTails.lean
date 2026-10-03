import MMNNTrain.Initialization.ProbabilityBounds.InitializationTails

/-!
Finite union bounds for the initialized trainable output-amplitude block.
This module concerns only those `Fin n` coordinates, rather than a global
event over all initialization parameters.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- The event that one trainable output-amplitude coordinate has absolute
value at least `ε`. -/
def outputAmplitudeAbsTailEvent (n r : ℕ) (k : Fin n) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ε ≤ |z (.outputAmplitude k)|}

/-- The event that some trainable output-amplitude coordinate has absolute
value at least `ε`. -/
def allOutputAmplitudeAbsTailEvent (n r : ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ k, outputAmplitudeAbsTailEvent n r k ε

/-- Membership in the output-amplitude event is exactly an entrywise
absolute-tail exceedance. -/
theorem mem_allOutputAmplitudeAbsTailEvent_iff (n r : ℕ) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ allOutputAmplitudeAbsTailEvent n r ε ↔
      ∃ k : Fin n, ε ≤ |z (.outputAmplitude k)| := by
  simp [allOutputAmplitudeAbsTailEvent, outputAmplitudeAbsTailEvent]

/-- The two-sided tail bound for one trainable output-amplitude coordinate. -/
theorem initialization_outputAmplitude_absTail_measure_le
    (n r : ℕ) (k : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outputAmplitudeAbsTailEvent n r k ε) ≤
      2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
  have hPos :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ z (.outputAmplitude k)} ≤
        Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) :=
    initialization_outputAmplitude_measure_ge_le n r k hε
  have hNeg :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ -z (.outputAmplitude k)} ≤
        Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
    simpa only [Pi.neg_apply] using
      (initialization_outputAmplitude_hasSubgaussianMGF n r k).neg.measure_ge_le hε
  rw [show outputAmplitudeAbsTailEvent n r k ε =
      {z | ε ≤ z (.outputAmplitude k)} ∪ {z | ε ≤ -z (.outputAmplitude k)} by
        ext z
        simp only [outputAmplitudeAbsTailEvent, Set.mem_ofPred_eq, Set.mem_union]
        exact le_abs]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε ≤ z (.outputAmplitude k)} ∪ {z | ε ≤ -z (.outputAmplitude k)}) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real {z | ε ≤ z (.outputAmplitude k)} +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real {z | ε ≤ -z (.outputAmplitude k)} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) +
        Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by ring

/-- A finite union bound for the entire initialized trainable
output-amplitude block. -/
theorem initialization_allOutputAmplitude_absTail_measure_le
    (n r : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allOutputAmplitudeAbsTailEvent n r ε) ≤
      ∑ _k : Fin n, 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allOutputAmplitudeAbsTailEvent n r ε) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ k, outputAmplitudeAbsTailEvent n r k ε) := rfl
    _ ≤ ∑ k, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (outputAmplitudeAbsTailEvent n r k ε) :=
      measureReal_iUnion_fintype_le (fun k : Fin n => outputAmplitudeAbsTailEvent n r k ε)
    _ ≤ ∑ _k : Fin n, 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
      apply Finset.sum_le_sum
      intro k _
      exact initialization_outputAmplitude_absTail_measure_le n r k hε

end

end MMNNTrain
