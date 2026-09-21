import MMNNTrain.AdaptiveCompactMargin
import MMNNTrain.CompactEventRegularization

/-!
Compactify a measurable adaptive-minor certificate before applying the
continuity-based uniform-margin argument.

The result is deliberately a reduction: the analytic input is a measurable
common-environment event on which some selected five-row minor is positive.
Inner regularity supplies the compact set needed by the existing margin
theorem, with its loss recorded explicitly.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A measurable pointwise-positive adaptive-minor event gives a compact
uniform-margin tail after spending any positive regularization slack.  The
strict total-mass hypothesis only rules out the empty compact subset. -/
theorem exists_pos_measure_adaptiveFiveRowMinorDetEvent_compl_le_of_measurable_pointwise
    {n r M : ℕ} (μ : Measure (NonAmplitudeEnvironment n r))
    [Measure.InnerRegularCompactLTTop μ] [IsFiniteMeasure μ]
    (A : Set (NonAmplitudeEnvironment n r)) (hA : MeasurableSet A)
    (x y : ℝ) {slack : ℝ≥0∞} (hslack : slack ≠ 0)
    (htotal : μ Aᶜ + slack < μ Set.univ)
    (hminor : ∀ e ∈ A, ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) :
    ∃ delta > 0,
      μ (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y delta)ᶜ ≤ μ Aᶜ + slack := by
  obtain ⟨K, hKA, hKcompact, hKcompl⟩ :=
    exists_isCompact_subset_measure_compl_le_add μ hA hslack
  have hKne : K.Nonempty := by
    by_contra hKne
    have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    have huniv : μ Set.univ ≤ μ Aᶜ + slack := by
      simpa only [hKempty, compl_empty] using hKcompl
    exact (not_le_of_gt htotal) huniv
  obtain ⟨delta, hdelta, htail⟩ :=
    exists_pos_measure_adaptiveFiveRowMinorDetEvent_compl_le_compact_compl
      K hKcompact hKne x y (fun e he ↦ hminor e (hKA he)) μ
  exact ⟨delta, hdelta, htail.trans hKcompl⟩

end

end MMNNTrain
