import Mathlib.MeasureTheory.Measure.Basic

/-!
Deterministic transfer of a five-coordinate absolute-value box across a
coordinatewise perturbation.  This deliberately has no measurability,
Gaussian, or independence assumptions.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The event that every one of five real coordinates lies in `[-t, t]`. -/
def finiteFiveAbsBoxEvent {Ω : Type*} (X : Ω → Fin 5 → ℝ) (t : ℝ) : Set Ω :=
  {ω | ∀ i, |X ω i| ≤ t}

/-- The event that every one of five real coordinates lies in its prescribed symmetric box. -/
def finiteFiveAbsBoxEventCoord {Ω : Type*} (X : Ω → Fin 5 → ℝ) (t : Fin 5 → ℝ) : Set Ω :=
  {ω | ∀ i, |X ω i| ≤ t i}

/-- On `good`, a coordinatewise `δ`-perturbation carries the radius-`t` box for `X`
into the radius-`t + δ` box for `Y`. -/
theorem finiteFiveAbsBoxEvent_subset_of_abs_sub_le
    {Ω : Type*} (good : Set Ω) (X Y : Ω → Fin 5 → ℝ) {t δ : ℝ}
    (hperturb : ∀ ω ∈ good, ∀ i, |X ω i - Y ω i| ≤ δ) :
    good ∩ finiteFiveAbsBoxEvent X t ⊆ finiteFiveAbsBoxEvent Y (t + δ) := by
  rintro ω ⟨hgood, hX⟩ i
  calc
    |Y ω i| = |(Y ω i - X ω i) + X ω i| := by rw [sub_add_cancel]
    _ ≤ |Y ω i - X ω i| + |X ω i| := abs_add_le _ _
    _ = |X ω i - Y ω i| + |X ω i| := by rw [abs_sub_comm]
    _ ≤ δ + t := add_le_add (hperturb ω hgood i) (hX i)
    _ = t + δ := add_comm _ _

/-- The corresponding monotonicity bound for an arbitrary measure. -/
theorem measure_inter_finiteFiveAbsBoxEvent_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (good : Set Ω) (X Y : Ω → Fin 5 → ℝ)
    {t δ : ℝ} (hperturb : ∀ ω ∈ good, ∀ i, |X ω i - Y ω i| ≤ δ) :
    μ (good ∩ finiteFiveAbsBoxEvent X t) ≤ μ (finiteFiveAbsBoxEvent Y (t + δ)) :=
  measure_mono (finiteFiveAbsBoxEvent_subset_of_abs_sub_le good X Y hperturb)

/-- On `good`, a coordinatewise perturbation carries a coordinatewise symmetric box for `X`
into the box with the coordinatewise enlarged radii for `Y`. -/
theorem finiteFiveAbsBoxEventCoord_subset_of_abs_sub_le
    {Ω : Type*} (good : Set Ω) (X Y : Ω → Fin 5 → ℝ) {t δ : Fin 5 → ℝ}
    (hperturb : ∀ ω ∈ good, ∀ i, |X ω i - Y ω i| ≤ δ i) :
    good ∩ finiteFiveAbsBoxEventCoord X t ⊆
      finiteFiveAbsBoxEventCoord Y (fun i ↦ t i + δ i) := by
  rintro ω ⟨hgood, hX⟩ i
  calc
    |Y ω i| = |(Y ω i - X ω i) + X ω i| := by rw [sub_add_cancel]
    _ ≤ |Y ω i - X ω i| + |X ω i| := abs_add_le _ _
    _ = |X ω i - Y ω i| + |X ω i| := by rw [abs_sub_comm]
    _ ≤ δ i + t i := add_le_add (hperturb ω hgood i) (hX i)
    _ = t i + δ i := add_comm _ _

/-- The coordinatewise version of the box-transfer measure bound. -/
theorem measure_inter_finiteFiveAbsBoxEventCoord_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (good : Set Ω) (X Y : Ω → Fin 5 → ℝ)
    {t δ : Fin 5 → ℝ} (hperturb : ∀ ω ∈ good, ∀ i, |X ω i - Y ω i| ≤ δ i) :
    μ (good ∩ finiteFiveAbsBoxEventCoord X t) ≤
      μ (finiteFiveAbsBoxEventCoord Y (fun i ↦ t i + δ i)) :=
  measure_mono (finiteFiveAbsBoxEventCoord_subset_of_abs_sub_le good X Y hperturb)

end

end MMNNTrain
