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

/-
The initialization ledgers often have one already-calibrated entry event and
several separately charged component events.  Iterating the binary lemma at
each call site obscures the exact union-bound charge, so keep the finite
five-event splice in one short reusable theorem.
-/

/-- Five lower bounds combine by the union bound when the four events added
after the first are measurable.  The nesting is left-associated, matching the
usual notation for a finite intersection in the initialization ledgers. -/
theorem measureReal_five_inter_lower_of_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (first second third fourth fifth : Set Ω)
    (hsecond : MeasurableSet second) (hthird : MeasurableSet third)
    (hfourth : MeasurableSet fourth) (hfifth : MeasurableSet fifth)
    {f₁ f₂ f₃ f₄ f₅ : ℝ}
    (hfirst : 1 - f₁ ≤ μ.real first)
    (hsecond_lower : 1 - f₂ ≤ μ.real second)
    (hthird_lower : 1 - f₃ ≤ μ.real third)
    (hfourth_lower : 1 - f₄ ≤ μ.real fourth)
    (hfifth_lower : 1 - f₅ ≤ μ.real fifth) :
    1 - (f₁ + f₂ + f₃ + f₄ + f₅) ≤
      μ.real ((((first ∩ second) ∩ third) ∩ fourth) ∩ fifth) := by
  have h12 := measureReal_inter_lower_of_lower μ first second hsecond
    hfirst hsecond_lower
  have h123 := measureReal_inter_lower_of_lower μ (first ∩ second) third hthird
    h12 hthird_lower
  have h1234 := measureReal_inter_lower_of_lower μ ((first ∩ second) ∩ third) fourth
    hfourth h123 hfourth_lower
  have h12345 := measureReal_inter_lower_of_lower μ (((first ∩ second) ∩ third) ∩ fourth)
    fifth hfifth h1234 hfifth_lower
  calc
    1 - (f₁ + f₂ + f₃ + f₄ + f₅) =
        (((((1 - f₁) + (1 - f₂) - 1) + (1 - f₃) - 1) +
          (1 - f₄) - 1) + (1 - f₅) - 1) := by ring
    _ ≤ μ.real ((((first ∩ second) ∩ third) ∩ fourth) ∩ fifth) := h12345

end MMNNTrain
