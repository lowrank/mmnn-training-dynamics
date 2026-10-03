import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveBoxPerturbation

/-!
The elementary good-event split that turns a five-score box transfer into an
unconditional anti-concentration bound.  No measurability of either event is needed.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A coordinatewise `δ`-perturbation on `good` bounds the unconditional `X` box event by
the failure of `good` plus the enlarged `Y` box event. -/
theorem measure_finiteFiveAbsBoxEvent_le_measure_compl_add
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (good : Set Ω) (X Y : Ω → Fin 5 → ℝ)
    {t δ : ℝ} (hperturb : ∀ ω ∈ good, ∀ i, |X ω i - Y ω i| ≤ δ) :
    μ (finiteFiveAbsBoxEvent X t) ≤
      μ goodᶜ + μ (finiteFiveAbsBoxEvent Y (t + δ)) := by
  calc
    μ (finiteFiveAbsBoxEvent X t) ≤
        μ (goodᶜ ∪ finiteFiveAbsBoxEvent Y (t + δ)) := measure_mono (by
          intro ω hX
          by_cases hgood : ω ∈ good
          · exact Or.inr
              (finiteFiveAbsBoxEvent_subset_of_abs_sub_le good X Y hperturb ⟨hgood, hX⟩)
          · exact Or.inl hgood)
    _ ≤ μ goodᶜ + μ (finiteFiveAbsBoxEvent Y (t + δ)) := measure_union_le _ _

/-- The same perturbative split retains the candidate event on `good`.  It is
useful when a conditional law is only invoked after the outer deterministic
comparison has already restricted to that event. -/
theorem measure_finiteFiveAbsBoxEvent_le_measure_compl_add_inter
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (good : Set Ω) (X Y : Ω → Fin 5 → ℝ)
    {t δ : ℝ} (hperturb : ∀ ω ∈ good, ∀ i, |X ω i - Y ω i| ≤ δ) :
    μ (finiteFiveAbsBoxEvent X t) ≤
      μ goodᶜ + μ (finiteFiveAbsBoxEvent Y (t + δ) ∩ good) := by
  calc
    μ (finiteFiveAbsBoxEvent X t) ≤
        μ (goodᶜ ∪ (finiteFiveAbsBoxEvent Y (t + δ) ∩ good)) := measure_mono (by
          intro ω hX
          by_cases hgood : ω ∈ good
          · exact Or.inr ⟨finiteFiveAbsBoxEvent_subset_of_abs_sub_le good X Y hperturb
              ⟨hgood, hX⟩, hgood⟩
          · exact Or.inl hgood)
    _ ≤ μ goodᶜ + μ (finiteFiveAbsBoxEvent Y (t + δ) ∩ good) := measure_union_le _ _

end

end MMNNTrain
