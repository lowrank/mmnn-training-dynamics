import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorSmallBall
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorTraceBound

/-!
The selected-five-row reference-cosine small ball specialized to the actual
compactified chord section. The determinant floor remains an explicit
environmental hypothesis; this file supplies only its deterministic trace
ceiling on unit inner-frequency support.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- On the unit inner-frequency event, a literal selected-five-row determinant
floor gives the compactified reference-cosine conditional energy small ball.
No probability estimate for that determinant event is asserted. -/
theorem measure_map_referenceCosineEnergy_compactifiedChord_le_of_fiveRowMinor_det
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ)
    (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {delta sigma u : ℝ} (hdelta : 0 < delta)
    (hdet : delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det)
    (hu : 0 ≤ u) (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ delta / 5 ^ 4) :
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
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)) ≤ u ^ 2 / 3} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_fiveRowMinor_det_trace
    (traceCap := 5) hn e target
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) htarget
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s hs hdelta hdet
    (trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five hn e x y s he)
    (by norm_num) hu hsigma hsigmaSq

/-- On the unit inner-frequency event, the width-sensitive selected-five-row
trace ceiling gives the compactified conditional energy small ball. No
probability estimate for the literal determinant floor is asserted. -/
theorem measure_map_referenceCosineEnergy_compactifiedChord_le_of_fiveRowMinor_det_div
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ)
    (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {delta sigma u : ℝ} (hdelta : 0 < delta)
    (hdet : delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det)
    (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4) :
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
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)) ≤ u ^ 2 / 3} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  exact measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_fiveRowMinor_det_trace
    (traceCap := 5 / (n : ℝ)) hn e target
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) htarget
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s hs hdelta hdet
    (trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five_div hn e x y s he)
    (div_pos (by norm_num) hn_real) hu hsigma hsigmaSq

end

end MMNNTrain
