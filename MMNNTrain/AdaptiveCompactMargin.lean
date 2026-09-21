import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveEvent
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorContinuity

/-!
Compactness upgrades a pointwise adaptive selected-five-row determinant
certificate to one uniform literal determinant floor.  This is deterministic:
it does not assert a probability lower tail for the resulting compact set.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- On a compact environment set, pointwise existence of a positive
injective selected reference-cosine minor gives a common adaptive determinant
floor. -/
theorem exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinor
    {n r M : ℕ} (K : Set (NonAmplitudeEnvironment n r)) (hK : IsCompact K)
    (hKne : K.Nonempty) (x y : ℝ)
    (hdet : ∀ e ∈ K, ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) :
    ∃ delta > 0, ∀ e ∈ K,
      e ∈ frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y delta := by
  classical
  let S : Finset {s : Fin 5 → Fin n // Function.Injective s} := Finset.univ
  obtain ⟨e1, he1⟩ := hKne
  have hKne' : K.Nonempty := ⟨e1, he1⟩
  obtain ⟨s1, hs1, _⟩ := hdet e1 he1
  let t1 : {s : Fin 5 → Fin n // Function.Injective s} := ⟨s1, hs1⟩
  have hSne : S.Nonempty := ⟨t1, Finset.mem_univ _⟩
  let D : {s : Fin 5 → Fin n // Function.Injective s} →
      NonAmplitudeEnvironment n r → ℝ := fun s e ↦
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s.1).det
  let F : NonAmplitudeEnvironment n r → ℝ := fun e ↦ S.sup' hSne fun s ↦ D s e
  have hDcont (s : {s : Fin 5 → Fin n // Function.Injective s}) : Continuous (D s) := by
    simpa only [D] using
      continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det
        (n := n) (r := r) (M := M) x y s.1
  have hFcont : Continuous F := by
    simpa only [F] using Continuous.finset_sup'_apply hSne (fun s _ ↦ hDcont s)
  obtain ⟨e0, he0, hmin⟩ := hK.exists_isMinOn hKne' hFcont.continuousOn
  obtain ⟨s0, hs0, hD0pos⟩ := hdet e0 he0
  let t0 : {s : Fin 5 → Fin n // Function.Injective s} := ⟨s0, hs0⟩
  have ht0 : t0 ∈ S := Finset.mem_univ _
  have hF0pos : 0 < F e0 := by
    have hle : D t0 e0 ≤ F e0 := by
      exact Finset.le_sup' (fun s ↦ D s e0) ht0
    exact lt_of_lt_of_le (by simpa only [D, t0] using hD0pos) hle
  refine ⟨F e0, hF0pos, ?_⟩
  intro e he
  obtain ⟨t, ht, hFt⟩ := Finset.exists_mem_eq_sup' hSne (fun s ↦ D s e)
  refine ⟨t.1, t.2, ?_⟩
  calc
    F e0 ≤ F e := hmin he
    _ = D t e := hFt

/-- A compact pointwise adaptive-rank certificate transfers its entire
probability mass to one measurable adaptive determinant event.  Thus the
only probabilistic input still needed is a width-uniform measure bound for
the compact rank certificate itself. -/
theorem exists_pos_measure_adaptiveFiveRowMinorDetEvent_compl_le_compact_compl
    {n r M : ℕ} (K : Set (NonAmplitudeEnvironment n r)) (hK : IsCompact K)
    (hKne : K.Nonempty) (x y : ℝ)
    (hdet : ∀ e ∈ K, ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det)
    (μ : MeasureTheory.Measure (NonAmplitudeEnvironment n r)) :
    ∃ delta > 0,
      μ (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y delta)ᶜ ≤ μ Kᶜ := by
  obtain ⟨delta, hdelta, hKsub⟩ :=
    exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinor
      K hK hKne x y hdet
  refine ⟨delta, hdelta, ?_⟩
  apply MeasureTheory.measure_mono
  exact Set.compl_subset_compl.mpr hKsub

end

end MMNNTrain
