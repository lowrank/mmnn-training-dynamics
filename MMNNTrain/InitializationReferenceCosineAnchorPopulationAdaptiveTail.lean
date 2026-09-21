import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveEvent
import MMNNTrain.InitializationReferenceCosineAnchorPopulationTailBridge

/-! Transfer of a fixed literal anchored-minor tail to the adaptive minor event. -/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A tail for one injective literal selected minor controls the complement of
the measurable adaptive reference-cosine minor event. -/
theorem measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_anchorTail
    {n r M : ℕ} (x y d : ℝ) (s : Fin 5 → Fin n) (hs : Function.Injective s)
    {c : ℝ≥0∞}
    (htail : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z)) s).det < d} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y d)ᶜ ≤ c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let A := frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
    (n := n) (r := r) (M := M) x y d
  let B := frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
    (n := n) (r := r) (M := M) x y d s
  have hnonamplitude : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hB : MeasurableSet B :=
    measurableSet_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent x y d s
  calc
    μ.map (nonAmplitudeEnvironmentTuple n r) Aᶜ ≤
        μ.map (nonAmplitudeEnvironmentTuple n r) Bᶜ := by
      exact measure_adaptiveFiveRowMinorDetEvent_compl_le_of_fixedMinor x y d s hs
        (μ.map (nonAmplitudeEnvironmentTuple n r))
    _ = μ {z | (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z))
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z)) s).det < d} := by
      rw [Measure.map_apply hnonamplitude hB.compl]
      congr 1
      ext z
      simp only [B, frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent,
        Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    _ ≤ c := htail

end

end MMNNTrain
