import MMNNTrain.Initialization.EntryEvent.InitializationTrainableTails

/-!
The finite union tail for every initialized hidden bias.  This isolates the
hidden-bias part of the trainable initialization ledger from hidden weights,
output amplitudes, and network-level bounds.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The event that some initialized hidden bias has absolute value at least
`b`. -/
def allHiddenBiasAbsTailEvent (n r : ℕ) (b : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i, hiddenBiasAbsTailEvent n r i b

/-- Membership in the all-hidden-bias tail has one explicit offending row. -/
theorem mem_allHiddenBiasAbsTailEvent_iff
    (n r : ℕ) (b : ℝ) (z : InitializationCoordinate n r → ℝ) :
    z ∈ allHiddenBiasAbsTailEvent n r b ↔
      ∃ i : Fin r, b ≤ |z (.hiddenBias i : InitializationCoordinate n r)| := by
  simp only [allHiddenBiasAbsTailEvent, hiddenBiasAbsTailEvent,
    Set.mem_iUnion, Set.mem_ofPred_eq]

/-- The finite hidden-bias union has the literal sum of its one-coordinate
Gaussian tails. -/
theorem initialization_allHiddenBias_absTail_measureReal_le
    (n r : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allHiddenBiasAbsTailEvent n r b) ≤
      ∑ _i : Fin r,
        2 * Real.exp (-b ^ 2 / (2 * (trainableVariance n : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (allHiddenBiasAbsTailEvent n r b) =
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (⋃ i, hiddenBiasAbsTailEvent n r i b) := rfl
    _ ≤ ∑ i, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (hiddenBiasAbsTailEvent n r i b) :=
      measureReal_iUnion_fintype_le (fun i : Fin r =>
        hiddenBiasAbsTailEvent n r i b)
    _ ≤ ∑ _i : Fin r,
        2 * Real.exp (-b ^ 2 / (2 * (trainableVariance n : ℝ))) := by
      apply Finset.sum_le_sum
      intro i _
      exact initialization_hiddenBias_absTail_measure_le n r i hb

/-- Compressing the finite row sum gives the exact all-hidden-bias bound
`2 r exp (-b² / (2 trainableVariance n))`. -/
theorem initialization_allHiddenBias_absTail_measureReal_le_two_mul_r_mul_exp
    (n r : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allHiddenBiasAbsTailEvent n r b) ≤
      2 * (r : ℝ) * Real.exp (-b ^ 2 /
        (2 * (trainableVariance n : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (allHiddenBiasAbsTailEvent n r b) ≤
        ∑ _i : Fin r,
          2 * Real.exp (-b ^ 2 / (2 * (trainableVariance n : ℝ))) :=
      initialization_allHiddenBias_absTail_measureReal_le n r hb
    _ = 2 * (r : ℝ) * Real.exp (-b ^ 2 /
        (2 * (trainableVariance n : ℝ))) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring

end

end MMNNTrain
