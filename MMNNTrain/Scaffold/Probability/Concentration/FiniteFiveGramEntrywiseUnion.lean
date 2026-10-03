import Mathlib.Data.Matrix.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
Finite-union bookkeeping for entrywise `5 × 5` covariance or Gram estimates.

This module turns separately supplied scalar tail bounds into one simultaneous
entrywise good event.  It contains no independence, concentration, or
population-margin assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The bad event that at least one of the `25` designated scalar entries fails. -/
def finiteFiveEntryBadEvent {Ω : Type*} (bad : Fin 5 → Fin 5 → Set Ω) : Set Ω :=
  ⋃ i, ⋃ j, bad i j

/-- Measurability of the finite entrywise union follows from that of its entries. -/
theorem measurableSet_finiteFiveEntryBadEvent
    {Ω : Type*} [MeasurableSpace Ω] (bad : Fin 5 → Fin 5 → Set Ω)
    (hbad : ∀ i j, MeasurableSet (bad i j)) :
    MeasurableSet (finiteFiveEntryBadEvent bad) := by
  apply MeasurableSet.iUnion
  intro i
  exact MeasurableSet.iUnion fun j ↦ hbad i j

/-- A `5 × 5` bad-event union is bounded by the sum of its `25` entry bounds. -/
theorem measureReal_finiteFiveEntryBadEvent_le_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (bad : Fin 5 → Fin 5 → Set Ω) :
    μ.real (finiteFiveEntryBadEvent bad) ≤ ∑ i, ∑ j, μ.real (bad i j) := by
  calc
    μ.real (finiteFiveEntryBadEvent bad) = μ.real (⋃ i, ⋃ j, bad i j) := rfl
    _ ≤ ∑ i, μ.real (⋃ j, bad i j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, ∑ j, μ.real (bad i j) := by
      apply Finset.sum_le_sum
      intro i _
      exact measureReal_iUnion_fintype_le (bad i)

/-- Uniform entrywise failure probability `c` gives the simultaneous bound `25 * c`. -/
theorem measureReal_finiteFiveEntryBadEvent_le_twentyFive_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (bad : Fin 5 → Fin 5 → Set Ω)
    {c : ℝ} (hbad : ∀ i j, μ.real (bad i j) ≤ c) :
    μ.real (finiteFiveEntryBadEvent bad) ≤ 25 * c := by
  calc
    μ.real (finiteFiveEntryBadEvent bad) ≤ ∑ i, ∑ j, μ.real (bad i j) :=
      measureReal_finiteFiveEntryBadEvent_le_sum μ bad
    _ ≤ ∑ i, ∑ j, c := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hbad i j
    _ = 25 * c := by
      norm_num [Fin.sum_univ_succ, mul_add, add_mul, ← add_assoc]
      ring

/-- The entrywise deviation bad event for a random real `5 × 5` matrix. -/
def finiteFiveGramEntryDeviationBadEvent
    {Ω : Type*} (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ)
    (epsilon : ℝ) : Set Ω :=
  finiteFiveEntryBadEvent fun i j ↦ {ω | epsilon < |G ω i j - A i j|}

/-- Measurability of the entrywise deviation event follows from entrywise measurability. -/
theorem measurableSet_finiteFiveGramEntryDeviationBadEvent
    {Ω : Type*} [MeasurableSpace Ω] (G : Ω → Matrix (Fin 5) (Fin 5) ℝ)
    (A : Matrix (Fin 5) (Fin 5) ℝ) (epsilon : ℝ)
    (hG : ∀ i j, Measurable fun ω ↦ G ω i j) :
    MeasurableSet (finiteFiveGramEntryDeviationBadEvent G A epsilon) := by
  apply measurableSet_finiteFiveEntryBadEvent
  intro i j
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hG i j).sub measurable_const))

/-- Outside the entrywise deviation bad event, every entry is within `epsilon`. -/
theorem not_mem_finiteFiveGramEntryDeviationBadEvent_iff
    {Ω : Type*} (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ)
    (epsilon : ℝ) (ω : Ω) :
    ω ∉ finiteFiveGramEntryDeviationBadEvent G A epsilon ↔
      ∀ i j, |G ω i j - A i j| ≤ epsilon := by
  simp only [finiteFiveGramEntryDeviationBadEvent, finiteFiveEntryBadEvent, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_exists, not_lt]

/-- Entrywise tail bounds combine into a simultaneous `5 × 5` deviation bound. -/
theorem measureReal_finiteFiveGramEntryDeviationBadEvent_le_twentyFive_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ) (epsilon c : ℝ)
    (htail : ∀ i j, μ.real {ω | epsilon < |G ω i j - A i j|} ≤ c) :
    μ.real (finiteFiveGramEntryDeviationBadEvent G A epsilon) ≤ 25 * c := by
  exact measureReal_finiteFiveEntryBadEvent_le_twentyFive_mul μ
    (fun i j ↦ {ω | epsilon < |G ω i j - A i j|}) htail

end

end MMNNTrain
