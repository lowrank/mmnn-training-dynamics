import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
A small reusable real-measure lower bound for intersecting a good event with
the complement of a tail event.
-/

namespace MMNNTrain

open MeasureTheory Set

/-- A lower bound for one event and an upper bound for a tail event give a
lower bound for their intersection with the tail complement. -/
theorem measureReal_inter_compl_lower_of_measure_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (good tail : Set Ω)
    {a b : ℝ} (hgood : a ≤ μ.real good) (htail : μ.real tail ≤ b) :
    a - b ≤ μ.real (good ∩ tailᶜ) := by
  have hsubset : good ⊆ (good ∩ tailᶜ) ∪ tail := by
    intro x hx
    by_cases htailx : x ∈ tail
    · exact Or.inr htailx
    · exact Or.inl ⟨hx, htailx⟩
  have hcover : μ.real good ≤
      μ.real (good ∩ tailᶜ) + μ.real tail :=
    (measureReal_mono hsubset).trans (measureReal_union_le _ _)
  calc
    a - b ≤ μ.real good - μ.real tail := sub_le_sub hgood htail
    _ ≤ μ.real (good ∩ tailᶜ) := by linarith

end MMNNTrain
