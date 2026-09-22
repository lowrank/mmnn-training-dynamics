import MMNNTrain.AdaptiveMinorWitness
import Mathlib.MeasureTheory.Measure.Regular

/-!
Compact positive-mass base sets for the literal adaptive five-row minor.

This is a qualitative bridge only.  It turns a support witness into one
compact set with a common determinant threshold; it does not supply a
width-uniform lower bound for that set's probability.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Under compact inner regularity, a positive literal selected minor at a
support point gives a compact positive-mass set on which one adaptive
determinant floor holds. -/
theorem exists_pos_measure_compact_adaptiveFiveRowMinorDetEvent_of_mem_support_of_positive_minor
    {n r M : ℕ} (x y : ℝ) (μ : Measure (NonAmplitudeEnvironment n r))
    [Measure.InnerRegularCompactLTTop μ] [IsFiniteMeasure μ]
    {e : NonAmplitudeEnvironment n r} (he : e ∈ μ.support)
    (hminor : ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) :
    ∃ delta > 0, ∃ K : Set (NonAmplitudeEnvironment n r), IsCompact K ∧ 0 < μ K ∧
      K ⊆ frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y delta := by
  obtain ⟨delta, hdelta, hpositive⟩ :=
    exists_pos_measure_adaptiveFiveRowMinorDetEvent_of_mem_support_of_positive_minor x y μ he hminor
  let E := frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
    (n := n) (r := r) (M := M) x y delta
  have hE : MeasurableSet E := by
    exact measurableSet_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
      x y delta
  obtain ⟨K, hKE, hKcompact, hKpositive⟩ :=
    hE.exists_lt_isCompact_of_ne_top (measure_ne_top μ E) (by simpa only [E] using hpositive)
  exact ⟨delta, hdelta, K, hKcompact, hKpositive, hKE⟩

/-- The compact base-set reduction specialized to the exact initialized
non-amplitude law.  Its hypotheses still require an explicit interior
positive-minor witness. -/
theorem exists_pos_measure_compact_map_adaptiveFiveRowMinorDetEvent_of_interior_positive_minor
    {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (x y : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hfrequency : ∀ j, z (.innerFrequency j) ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, z (.innerPhase j) ∈ Set.Ioo (-1 : ℝ) 1)
    (houterBias : ∀ j, z (.outerBias j) ∈ Set.Ioo (-Real.pi) Real.pi)
    (hminor : ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z)) s).det) :
    ∃ delta > 0, ∃ K : Set (NonAmplitudeEnvironment n r), IsCompact K ∧
      0 < ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)) K ∧
      K ⊆ frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y delta := by
  exact exists_pos_measure_compact_adaptiveFiveRowMinorDetEvent_of_mem_support_of_positive_minor
    x y _ (mem_support_nonAmplitudeEnvironmentTuple hn hr hfrequency hphase houterBias) hminor

end

end MMNNTrain
