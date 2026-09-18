import MMNNTrain.ConditionalKernelTailIntegration

/-!
Conditional-kernel tail integration on a measurable environment event.
This keeps a fiberwise estimate local to a good environment set and charges
the complement, rather than requiring an unrealistically uniform bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A fiberwise target-event bound valid only on a measurable environment event gives a global
bound after charging the environment complement. -/
theorem HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ P)
    {A : Set 𝓧} {B : Set 𝓨} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hκ : ∀ x ∈ A, κ x B ≤ c) :
    P (Y ⁻¹' B) ≤ P.map X Aᶜ + c := by
  let _ : IsProbabilityMeasure (P.map X) :=
    Measure.isProbabilityMeasure_map h.aemeasurable_fst
  have hinter : P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c := by
    calc
      P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c * P.map X A :=
        HasCondDistrib.measure_inter_preimage_le_mul h hA hB hκ
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := mul_one _
  calc
    P (Y ⁻¹' B) ≤ P ({ω | X ω ∈ Aᶜ} ∪ {ω | X ω ∈ A ∧ Y ω ∈ B}) := by
      apply measure_mono
      intro ω hω
      by_cases hAω : X ω ∈ A
      · exact Or.inr ⟨hAω, hω⟩
      · exact Or.inl hAω
    _ ≤ P {ω | X ω ∈ Aᶜ} + P {ω | X ω ∈ A ∧ Y ω ∈ B} := measure_union_le _ _
    _ = P (X ⁻¹' Aᶜ) + P {ω | X ω ∈ A ∧ Y ω ∈ B} := by
      rfl
    _ = P.map X Aᶜ + P {ω | X ω ∈ A ∧ Y ω ∈ B} := by
      rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst hA.compl]
    _ ≤ P.map X Aᶜ + c := add_le_add (le_refl _) hinter

/-- A conditional bound on `A` can be combined with any raw good event whose
points outside a displayed bad set land in `A`.  This localized form avoids
charging the complement of `A` when that complement is already covered by the
outer good-event split. -/
theorem HasCondDistrib.measure_preimage_inter_le_measure_add_of_cover_on
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ P)
    {A : Set 𝓧} {B : Set 𝓨} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hκ : ∀ x ∈ A, κ x B ≤ c) {good bad : Set Ω}
    (hcover : ∀ ω ∈ good, ω ∈ bad ∨ X ω ∈ A) :
    P (Y ⁻¹' B ∩ good) ≤ P bad + c := by
  let _ : IsProbabilityMeasure (P.map X) :=
    Measure.isProbabilityMeasure_map h.aemeasurable_fst
  have hinter : P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c := by
    calc
      P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c * P.map X A :=
        HasCondDistrib.measure_inter_preimage_le_mul h hA hB hκ
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := mul_one _
  calc
    P (Y ⁻¹' B ∩ good) ≤ P (bad ∪ {ω | X ω ∈ A ∧ Y ω ∈ B}) := by
      apply measure_mono
      intro ω hω
      obtain hbad | hAω := hcover ω hω.2
      · exact Or.inl hbad
      · exact Or.inr ⟨hAω, hω.1⟩
    _ ≤ P bad + P {ω | X ω ∈ A ∧ Y ω ∈ B} := measure_union_le _ _
    _ ≤ P bad + c := add_le_add (le_refl _) hinter

end

end MMNNTrain
