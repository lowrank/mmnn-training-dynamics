import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
A real-probability lower bound for the intersection of two good events.
-/

namespace MMNNTrain

open MeasureTheory Set

/-- Two real-probability lower bounds give their union-bound lower estimate
for the intersection, provided the second event is measurable. -/
theorem measureReal_inter_lower_of_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (first second : Set Ω) (hsecond : MeasurableSet second)
    {a b : ℝ} (hfirst : a ≤ μ.real first) (hsecond_lower : b ≤ μ.real second) :
    a + b - 1 ≤ μ.real (first ∩ second) := by
  have htail : μ.real secondᶜ ≤ 1 - b := by
    have hcomplement : μ.real second + μ.real secondᶜ = 1 :=
      probReal_add_probReal_compl hsecond
    linarith
  calc
    a + b - 1 = a - (1 - b) := by ring
    _ ≤ μ.real (first ∩ (secondᶜ)ᶜ) :=
      measureReal_inter_compl_lower_of_measure_le μ first secondᶜ hfirst htail
    _ = μ.real (first ∩ second) := by simp

end MMNNTrain
