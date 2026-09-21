import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorContinuity
import
  MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorQuantitativeMargin
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorTraceBound

/-!
An unconditional deterministic compactness splice for the literal selected
compactified reference-cosine minor.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- On a compact unit-frequency set, pointwise positivity of the literal
selected Gram determinant gives one uniform fifth-singular-value margin. -/
theorem exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMargin
    {n r M : ℕ} (hn : n ≠ 0) (K : Set (NonAmplitudeEnvironment n r))
    (hK : IsCompact K) (hKne : K.Nonempty) (x y : ℝ) (s : Fin 5 → Fin n)
    (hfrequency : ∀ e ∈ K, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hdet : ∀ e ∈ K,
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) :
    ∃ sigma > 0, ∀ e ∈ K,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) 4 := by
  let D : NonAmplitudeEnvironment n r → ℝ := fun e ↦
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det
  have hDcont : Continuous D := by
    simpa only [D] using
      continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det
        (n := n) (r := r) (M := M) x y s
  obtain ⟨e0, he0, hmin⟩ := hK.exists_isMinOn hKne hDcont.continuousOn
  have hDpos : 0 < D e0 := hdet e0 he0
  let traceCap : ℝ := 5 / (n : ℝ)
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have htraceCap : 0 < traceCap := div_pos (by norm_num) hnpos
  have hratio : 0 < D e0 / traceCap ^ 4 := div_pos hDpos (pow_pos htraceCap _)
  refine ⟨Real.sqrt (D e0 / traceCap ^ 4), Real.sqrt_pos.2 hratio, ?_⟩
  intro e he
  apply
  frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_lower_of_det_trace
    e (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s hDpos
  · change D e0 ≤ D e
    exact hmin he
  · simpa only [traceCap] using
      trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five_div
        hn e x y s (hfrequency e he)
  · exact htraceCap
  · exact Real.sqrt_pos.2 hratio
  · exact le_of_eq (Real.sq_sqrt (le_of_lt hratio))

end

end MMNNTrain
