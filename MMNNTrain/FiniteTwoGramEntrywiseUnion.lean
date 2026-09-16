import Mathlib.Data.Matrix.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
Finite-union bookkeeping for entrywise `2 × 2` Gram estimates.

The results here turn four supplied scalar deviations into one simultaneous
event.  They make no independence, concentration, or reference-margin claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The bad event that at least one of the four designated scalar entries fails. -/
def finiteTwoEntryBadEvent {Ω : Type*} (bad : Fin 2 → Fin 2 → Set Ω) : Set Ω :=
  ⋃ i, ⋃ j, bad i j

/-- Measurability of the four-entry union follows from that of its entries. -/
theorem measurableSet_finiteTwoEntryBadEvent
    {Ω : Type*} [MeasurableSpace Ω] (bad : Fin 2 → Fin 2 → Set Ω)
    (hbad : ∀ i j, MeasurableSet (bad i j)) :
    MeasurableSet (finiteTwoEntryBadEvent bad) := by
  apply MeasurableSet.iUnion
  intro i
  exact MeasurableSet.iUnion fun j ↦ hbad i j

/-- A four-entry bad-event union is bounded by the sum of its entry bounds. -/
theorem measureReal_finiteTwoEntryBadEvent_le_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (bad : Fin 2 → Fin 2 → Set Ω) :
    μ.real (finiteTwoEntryBadEvent bad) ≤ ∑ i, ∑ j, μ.real (bad i j) := by
  calc
    μ.real (finiteTwoEntryBadEvent bad) = μ.real (⋃ i, ⋃ j, bad i j) := rfl
    _ ≤ ∑ i, μ.real (⋃ j, bad i j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, ∑ j, μ.real (bad i j) := by
      apply Finset.sum_le_sum
      intro i _
      exact measureReal_iUnion_fintype_le (bad i)

/-- Uniform entrywise failure probability `c` gives the simultaneous `4 * c` bound. -/
theorem measureReal_finiteTwoEntryBadEvent_le_four_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (bad : Fin 2 → Fin 2 → Set Ω)
    {c : ℝ} (hbad : ∀ i j, μ.real (bad i j) ≤ c) :
    μ.real (finiteTwoEntryBadEvent bad) ≤ 4 * c := by
  calc
    μ.real (finiteTwoEntryBadEvent bad) ≤ ∑ i, ∑ j, μ.real (bad i j) :=
      measureReal_finiteTwoEntryBadEvent_le_sum μ bad
    _ ≤ ∑ i, ∑ j, c := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hbad i j
    _ = 4 * c := by
      norm_num [Fin.sum_univ_succ, mul_add, add_mul, ← add_assoc]
      ring

/-- The entrywise deviation bad event for a random real `2 × 2` matrix. -/
def finiteTwoGramEntryDeviationBadEvent
    {Ω : Type*} (G : Ω → Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (epsilon : ℝ) : Set Ω :=
  finiteTwoEntryBadEvent fun i j ↦ {ω | epsilon < |G ω i j - A i j|}

/-- Measurability of the two-by-two entrywise deviation event. -/
theorem measurableSet_finiteTwoGramEntryDeviationBadEvent
    {Ω : Type*} [MeasurableSpace Ω] (G : Ω → Matrix (Fin 2) (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (epsilon : ℝ)
    (hG : ∀ i j, Measurable fun ω ↦ G ω i j) :
    MeasurableSet (finiteTwoGramEntryDeviationBadEvent G A epsilon) := by
  apply measurableSet_finiteTwoEntryBadEvent
  intro i j
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hG i j).sub measurable_const))

/-- Outside the entrywise deviation event, all four entries are within `epsilon`. -/
theorem not_mem_finiteTwoGramEntryDeviationBadEvent_iff
    {Ω : Type*} (G : Ω → Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (epsilon : ℝ) (ω : Ω) :
    ω ∉ finiteTwoGramEntryDeviationBadEvent G A epsilon ↔
      ∀ i j, |G ω i j - A i j| ≤ epsilon := by
  simp only [finiteTwoGramEntryDeviationBadEvent, finiteTwoEntryBadEvent, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_exists, not_lt]

/-- Four scalar entry tails combine into a simultaneous two-by-two Gram tail. -/
theorem measureReal_finiteTwoGramEntryDeviationBadEvent_le_four_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (epsilon c : ℝ)
    (htail : ∀ i j, μ.real {ω | epsilon < |G ω i j - A i j|} ≤ c) :
    μ.real (finiteTwoGramEntryDeviationBadEvent G A epsilon) ≤ 4 * c := by
  exact measureReal_finiteTwoEntryBadEvent_le_four_mul μ
    (fun i j ↦ {ω | epsilon < |G ω i j - A i j|}) htail

end

end MMNNTrain
