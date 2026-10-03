import MMNNTrain.Scaffold.Probability.Concentration.FiniteFiveGramEntrywiseUnion

/-!
ENNReal finite-union bookkeeping for entrywise `5 × 5` covariance or Gram estimates.

This is the measure-valued counterpart of `FiniteFiveGramEntrywiseUnion`.  It
keeps probability bounds in `ℝ≥0∞`, so conditional-kernel and measure estimates
can use the finite union bound without a conversion through `Measure.real`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A `5 × 5` bad-event union is bounded by the sum of its `25` ENNReal entry charges. -/
theorem measure_finiteFiveEntryBadEvent_le_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (bad : Fin 5 → Fin 5 → Set Ω) :
    μ (finiteFiveEntryBadEvent bad) ≤ ∑ i, ∑ j, μ (bad i j) := by
  calc
    μ (finiteFiveEntryBadEvent bad) = μ (⋃ i, ⋃ j, bad i j) := rfl
    _ ≤ ∑ i, μ (⋃ j, bad i j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, ∑ j, μ (bad i j) := by
      apply Finset.sum_le_sum
      intro i _
      exact measure_iUnion_fintype_le _ _

/-- Uniform ENNReal entry charge `c` gives the simultaneous bound `25 * c`. -/
theorem measure_finiteFiveEntryBadEvent_le_twentyFive_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (bad : Fin 5 → Fin 5 → Set Ω)
    {c : ENNReal} (hbad : ∀ i j, μ (bad i j) ≤ c) :
    μ (finiteFiveEntryBadEvent bad) ≤ 25 * c := by
  calc
    μ (finiteFiveEntryBadEvent bad) ≤ ∑ i, ∑ j, μ (bad i j) :=
      measure_finiteFiveEntryBadEvent_le_sum μ bad
    _ ≤ ∑ i, ∑ j, c := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hbad i j
    _ = 25 * c := by
      norm_num [Fin.sum_univ_succ, mul_add, add_mul, ← add_assoc]
      ring

/-- The ENNReal sum bound specialized to the entrywise Gram-deviation event. -/
theorem measure_finiteFiveGramEntryDeviationBadEvent_le_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ) (epsilon : ℝ) :
    μ (finiteFiveGramEntryDeviationBadEvent G A epsilon) ≤
      ∑ i, ∑ j, μ {ω | epsilon < |G ω i j - A i j|} := by
  exact measure_finiteFiveEntryBadEvent_le_sum μ
    (fun i j ↦ {ω | epsilon < |G ω i j - A i j|})

/-- ENNReal entrywise tails combine into a simultaneous `5 × 5` deviation bound. -/
theorem measure_finiteFiveGramEntryDeviationBadEvent_le_twentyFive_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ)
    (epsilon : ℝ) {c : ENNReal}
    (htail : ∀ i j, μ {ω | epsilon < |G ω i j - A i j|} ≤ c) :
    μ (finiteFiveGramEntryDeviationBadEvent G A epsilon) ≤ 25 * c := by
  exact measure_finiteFiveEntryBadEvent_le_twentyFive_mul μ
    (fun i j ↦ {ω | epsilon < |G ω i j - A i j|}) htail

end

end MMNNTrain
