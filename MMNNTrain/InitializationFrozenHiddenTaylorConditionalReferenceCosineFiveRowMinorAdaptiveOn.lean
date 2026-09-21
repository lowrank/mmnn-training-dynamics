import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorSmallBall
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorTraceBound

/-!
The fibrewise adaptive selected-five-row reference-cosine small ball.

The selector is used only after an environment has been fixed. Consequently
an existential selected-minor certificate needs no measurable-selection lemma.
This is deliberately a conditional-energy statement: a probability tail for
the determinant certificate remains a separate analytic input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- On each environment in `E`, an existential certified five-row minor gives
the literal compactified reference-cosine conditional-energy small ball. No
measurability or probability estimate for the selected row minor is claimed. -/
theorem
    measure_map_referenceCosineEnergy_compactifiedChord_le_of_adaptiveFiveRowMinor_det_div_on
    {n r M : ℕ} (hn : n ≠ 0) (E : Set (NonAmplitudeEnvironment n r))
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ)
    (hfrequency : ∀ e ∈ E, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {delta sigma u : ℝ} (hdelta : 0 < delta)
    (hminor : ∀ e ∈ E, ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det)
    (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4) :
    ∀ e ∈ E,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi |
          inner ℝ
            (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
              (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target
                (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) htarget
                (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)))
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target
              (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) htarget
              (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)) ≤
                u ^ 2 / 3} ≤
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  intro e he
  obtain ⟨s, hs, hdet⟩ := hminor e he
  have hnReal : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  exact measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_fiveRowMinor_det_trace
    (traceCap := 5 / (n : ℝ)) hn e target
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) htarget
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s hs hdelta hdet
    (trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five_div
      hn e x y s (hfrequency e he))
    (div_pos (by norm_num) hnReal) hu hsigma hsigmaSq

end

end MMNNTrain
