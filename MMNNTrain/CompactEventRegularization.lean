import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
Compact regularization of a measurable high-probability event.

The analytic layer often proves a measurable event first, while a later
continuity argument needs a compact subset.  In a finite measure on a
finite-dimensional Borel space, inner regularity supplies that subset with an
explicit additive complement loss.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A measurable event of finite measure has a compact subset whose complement
costs at most the original complement plus any prescribed positive slack. -/
theorem exists_isCompact_subset_measure_compl_le_add
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
    (μ : Measure X) [Measure.InnerRegularCompactLTTop μ] [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {epsilon : ℝ≥0∞} (hepsilon : epsilon ≠ 0) :
    ∃ K : Set X, K ⊆ A ∧ IsCompact K ∧ μ Kᶜ ≤ μ Aᶜ + epsilon := by
  obtain ⟨K, hKA, hKcompact, hremainder⟩ :=
    hA.exists_isCompact_sdiff_lt (measure_ne_top μ A) hepsilon
  have hmeasure : μ A ≤ μ K + epsilon :=
    (measure_sdiff_le_iff_le_add hKcompact.measurableSet.nullMeasurableSet hKA
      (measure_ne_top μ K)).mp hremainder.le
  exact ⟨K, hKA, hKcompact,
    measure_compl_le_add_of_le_add hA hKcompact.measurableSet hmeasure⟩

end

end MMNNTrain
