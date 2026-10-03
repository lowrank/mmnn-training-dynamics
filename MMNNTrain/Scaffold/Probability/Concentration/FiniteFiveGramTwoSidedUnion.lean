import MMNNTrain.Scaffold.Probability.Concentration.FiniteFiveGramEntrywiseUnion

/-!
Finite two-sided union bookkeeping for entrywise `5 × 5` Gram deviations.

Separate upper and lower scalar tails are converted to the absolute-deviation
event and then charged by the existing finite-entry union bound.  No
independence, concentration, or population-margin assertion is made here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The simultaneous failure event obtained from upper and lower entrywise bad events. -/
def finiteFiveEntryTwoSidedBadEvent {Ω : Type*} (upper lower : Fin 5 → Fin 5 → Set Ω) :
    Set Ω :=
  finiteFiveEntryBadEvent fun i j ↦ upper i j ∪ lower i j

/-- Separate uniform upper and lower entrywise charges give a `25 * (cUpper + cLower)`
bound for their simultaneous failure event. -/
theorem measureReal_finiteFiveEntryTwoSidedBadEvent_le_twentyFive_mul_add
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (upper lower : Fin 5 → Fin 5 → Set Ω)
    {cUpper cLower : ℝ} (hupper : ∀ i j, μ.real (upper i j) ≤ cUpper)
    (hlower : ∀ i j, μ.real (lower i j) ≤ cLower) :
    μ.real (finiteFiveEntryTwoSidedBadEvent upper lower) ≤ 25 * (cUpper + cLower) := by
  apply measureReal_finiteFiveEntryBadEvent_le_twentyFive_mul μ
  intro i j
  calc
    μ.real (upper i j ∪ lower i j) ≤ μ.real (upper i j) + μ.real (lower i j) :=
      measureReal_union_le _ _
    _ ≤ cUpper + cLower := add_le_add (hupper i j) (hlower i j)

/-- With a common scalar charge `c`, the two-sided `5 × 5` failure event costs `50 * c`. -/
theorem measureReal_finiteFiveEntryTwoSidedBadEvent_le_fifty_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (upper lower : Fin 5 → Fin 5 → Set Ω)
    {c : ℝ} (hupper : ∀ i j, μ.real (upper i j) ≤ c)
    (hlower : ∀ i j, μ.real (lower i j) ≤ c) :
    μ.real (finiteFiveEntryTwoSidedBadEvent upper lower) ≤ 50 * c := by
  calc
    μ.real (finiteFiveEntryTwoSidedBadEvent upper lower) ≤ 25 * (c + c) :=
      measureReal_finiteFiveEntryTwoSidedBadEvent_le_twentyFive_mul_add μ upper lower hupper hlower
    _ = 50 * c := by ring

private theorem lt_abs_iff_lt_or_lt_neg (epsilon x : ℝ) :
    epsilon < |x| ↔ epsilon < x ∨ x < -epsilon := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · exact Or.inl (by simpa [abs_of_nonneg hx] using h)
    · right
      rw [abs_of_neg (lt_of_not_ge hx)] at h
      linarith
  · intro h
    rcases h with h | h
    · exact h.trans_le (le_abs_self x)
    · have hneg : epsilon < -x := by linarith
      exact hneg.trans_le (neg_le_abs x)

/-- The usual absolute-deviation event is exactly the union of its entrywise upper and lower
deviation events. -/
theorem finiteFiveGramEntryDeviationBadEvent_eq_twoSided
    {Ω : Type*} (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ)
    (epsilon : ℝ) :
    finiteFiveGramEntryDeviationBadEvent G A epsilon =
      finiteFiveEntryTwoSidedBadEvent
        (fun i j ↦ {ω | epsilon < G ω i j - A i j})
        (fun i j ↦ {ω | G ω i j - A i j < -epsilon}) := by
  ext ω
  simp only [finiteFiveGramEntryDeviationBadEvent, finiteFiveEntryTwoSidedBadEvent,
    finiteFiveEntryBadEvent, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨i, j, (lt_abs_iff_lt_or_lt_neg epsilon (G ω i j - A i j)).mp h⟩
  · rintro ⟨i, j, h⟩
    exact ⟨i, j, (lt_abs_iff_lt_or_lt_neg epsilon (G ω i j - A i j)).mpr h⟩

/-- Per-entry upper and lower deviation tails give an absolute-deviation bound with charge
`25 * (cUpper + cLower)`. -/
theorem measureReal_finiteFiveGramEntryDeviationBadEvent_le_twentyFive_mul_add
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ) (epsilon : ℝ)
    {cUpper cLower : ℝ}
    (hupper : ∀ i j, μ.real {ω | epsilon < G ω i j - A i j} ≤ cUpper)
    (hlower : ∀ i j, μ.real {ω | G ω i j - A i j < -epsilon} ≤ cLower) :
    μ.real (finiteFiveGramEntryDeviationBadEvent G A epsilon) ≤ 25 * (cUpper + cLower) := by
  rw [finiteFiveGramEntryDeviationBadEvent_eq_twoSided]
  exact measureReal_finiteFiveEntryTwoSidedBadEvent_le_twentyFive_mul_add μ _ _ hupper hlower

/-- A common one-sided scalar tail `c` gives the absolute-deviation union charge `50 * c`. -/
theorem measureReal_finiteFiveGramEntryDeviationBadEvent_le_fifty_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ) (epsilon c : ℝ)
    (hupper : ∀ i j, μ.real {ω | epsilon < G ω i j - A i j} ≤ c)
    (hlower : ∀ i j, μ.real {ω | G ω i j - A i j < -epsilon} ≤ c) :
    μ.real (finiteFiveGramEntryDeviationBadEvent G A epsilon) ≤ 50 * c := by
  calc
    μ.real (finiteFiveGramEntryDeviationBadEvent G A epsilon) ≤ 25 * (c + c) :=
      measureReal_finiteFiveGramEntryDeviationBadEvent_le_twentyFive_mul_add μ G A epsilon
        hupper hlower
    _ = 50 * c := by ring

end

end MMNNTrain
