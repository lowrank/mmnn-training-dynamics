import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenWeightRowEnergyTail

/-!
Finite-union concentration for the squared energies of every initialized
hidden-weight row.  The result keeps the finite row sum first, then exposes
the `2 r n exp (-3 τ / 2)` form used by later probability budgets.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The event that at least one initialized hidden-weight row has squared
Euclidean energy at least `τ`. -/
def allHiddenWeightRowEnergyTailEvent (n r : ℕ) (τ : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i, hiddenWeightRowEnergyTailEvent n r i τ

/-- A finite union over hidden rows preserves the one-row row-energy tail,
with the row count retained as a literal finite sum. -/
theorem initialization_allHiddenWeight_row_energy_tail_measureReal_le
    (n r : ℕ) (hn : n ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allHiddenWeightRowEnergyTailEvent n r τ) ≤
      ∑ _i : Fin r, 2 * (n : ℝ) * Real.exp (-(3 * τ / 2)) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (allHiddenWeightRowEnergyTailEvent n r τ) =
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (⋃ i, hiddenWeightRowEnergyTailEvent n r i τ) := rfl
    _ ≤ ∑ i, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (hiddenWeightRowEnergyTailEvent n r i τ) :=
      measureReal_iUnion_fintype_le
        (fun i : Fin r => hiddenWeightRowEnergyTailEvent n r i τ)
    _ ≤ ∑ _i : Fin r, 2 * (n : ℝ) * Real.exp (-(3 * τ / 2)) := by
      apply Finset.sum_le_sum
      intro i _
      exact initialization_hiddenWeight_row_energy_tail_measureReal_le_two_mul_n_mul_exp
        n r hn i hτ

/-- The preceding finite union has the explicit exponential bound
`2 r n exp (-3 τ / 2)`. -/
theorem initialization_allHiddenWeight_row_energy_tail_measureReal_le_two_mul_r_mul_n_mul_exp
    (n r : ℕ) (hn : n ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allHiddenWeightRowEnergyTailEvent n r τ) ≤
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * τ / 2)) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (allHiddenWeightRowEnergyTailEvent n r τ) ≤
        ∑ _i : Fin r, 2 * (n : ℝ) * Real.exp (-(3 * τ / 2)) :=
      initialization_allHiddenWeight_row_energy_tail_measureReal_le n r hn hτ
    _ = 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * τ / 2)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring

end

end MMNNTrain
