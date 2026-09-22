import MMNNTrain.AdaptiveCompactMargin
import MMNNTrain.InitializationRawSupport

/-!
The support-level base-success reduction for the literal adaptive five-row
reference-cosine determinant event.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- A positive literal selected minor at one point of the support gives a
positive-probability adaptive determinant event.  This is a base-success
statement only: it supplies neither a uniform mass nor amplification. -/
theorem exists_pos_measure_adaptiveFiveRowMinorDetEvent_of_mem_support_of_positive_minor
    {n r M : ℕ} (x y : ℝ) (μ : Measure (NonAmplitudeEnvironment n r))
    {e : NonAmplitudeEnvironment n r} (he : e ∈ μ.support)
    (hminor : ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) :
    ∃ delta > 0,
      0 < μ (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y delta) := by
  obtain ⟨s, hs, hdet⟩ := hminor
  let f : NonAmplitudeEnvironment n r → ℝ := fun e ↦
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det
  let delta := f e / 2
  let U := {e | delta < f e}
  have hdelta : 0 < delta := by
    dsimp only [delta, f]
    linarith
  have hUopen : IsOpen U := by
    dsimp only [U]
    exact isOpen_lt continuous_const (by
      simpa only [f] using
        (continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det
          (n := n) (r := r) (M := M) x y s))
  have heU : e ∈ U := by
    change f e / 2 < f e
    simpa only [f] using half_lt_self hdet
  have hUpos : 0 < μ U :=
    (Measure.mem_support_iff_forall e).mp he U (hUopen.mem_nhds heU)
  refine ⟨delta, hdelta, hUpos.trans_le ?_⟩
  apply measure_mono
  intro e heU
  exact ⟨s, hs, (show delta < f e from heU).le⟩

/-- The preceding support reduction specialized to the exact initialized
non-amplitude law.  An explicit interior initialization witness with a
positive literal minor therefore gives a genuine base-success probability. -/
theorem exists_pos_measure_map_adaptiveFiveRowMinorDetEvent_of_interior_positive_minor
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
    ∃ delta > 0,
      0 < ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
          (n := n) (r := r) (M := M) x y delta) := by
  exact exists_pos_measure_adaptiveFiveRowMinorDetEvent_of_mem_support_of_positive_minor x y _
    (mem_support_nonAmplitudeEnvironmentTuple hn hr hfrequency hphase houterBias) hminor

end

end MMNNTrain
