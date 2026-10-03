import MMNNTrain.Initialization.Compression.Spectral.InitializationLowerCutoffFiniteRankAmplitudeTail

/-!
# Rank-sized scalar ledger for adaptive cutoff-band exposure

The lower-cutoff amplitude event now costs its allocated Gaussian failure
probability, rather than the old ambient-width Markov charge.  The other two
exposed bounds retain their literal strict-high source and output-bias tails.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The three scalar conditioning bounds with a finite-rank Gaussian lower
amplitude radius. -/
theorem measureReal_map_initializationAdaptiveCutoffBandInitialBoundsEvent_compl_le_finiteRank
    {n r M : ℕ} (hn : n ≠ 0) (sigma tau highRadius B : ℝ)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
      (initializationAdaptiveCutoffBandInitialBoundsEvent n r M target htarget tau
        (initializationLowerCutoffFiniteRankGaussianRadius r M delta)
        highRadius (B + ‖continuousTargetL2 target htarget‖))ᶜ ≤
      delta +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationActualStrictHighSourceTailEvent n r M tau highRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outputBiasAbsTailEvent n r B) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
  let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
  let L := initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r lowerRadius
  let H := initializationAdaptiveCutoffBandStrictHighSourceBoundEvent n r M tau highRadius
  let R := initializationAdaptiveCutoffBandResidualBoundEvent n r target htarget
    (B + ‖continuousTargetL2 target htarget‖)
  have hL : (μ.map X).real Lᶜ ≤ delta := by
    have htail :=
      measure_map_initializationAdaptiveCutoffBandLowerRadiusBoundEvent_compl_le_finiteRank
        (n := n) (r := r) (M := M) hn sigma hdelta hdeltaOne
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    change ((μ.map X) Lᶜ).toReal ≤ delta
    simpa only [μ, X, L, lowerRadius, ENNReal.toReal_ofReal hdelta.le] using hreal
  have hH : (μ.map X).real Hᶜ ≤ μ.real
      (initializationActualStrictHighSourceTailEvent n r M tau highRadius) := by
    simpa only [μ, X, H, initializationActualStrictHighSourceTailEvent] using
      measureReal_map_initializationAdaptiveCutoffBandStrictHighSourceBoundEvent_compl_le_raw
        sigma tau highRadius hcutoff
  have hR : (μ.map X).real Rᶜ ≤ μ.real (outputBiasAbsTailEvent n r B) := by
    simpa only [μ, X, R] using
      measureReal_map_initializationAdaptiveCutoffBandResidualBoundEvent_compl_le_outputBiasTail
        sigma target htarget B
  have hcover : (L ∩ H ∩ R)ᶜ ⊆ (Lᶜ ∪ Hᶜ) ∪ Rᶜ := by
    intro x hx
    by_cases hxL : x ∈ L
    · by_cases hxH : x ∈ H
      · by_cases hxR : x ∈ R
        · exact False.elim (hx ⟨⟨hxL, hxH⟩, hxR⟩)
        · exact Or.inr hxR
      · exact Or.inl (Or.inr hxH)
    · exact Or.inl (Or.inl hxL)
  change (μ.map X).real (L ∩ H ∩ R)ᶜ ≤ _
  calc
    (μ.map X).real (L ∩ H ∩ R)ᶜ ≤
        (μ.map X).real ((Lᶜ ∪ Hᶜ) ∪ Rᶜ) := measureReal_mono hcover
    _ ≤ ((μ.map X).real Lᶜ + (μ.map X).real Hᶜ) +
        (μ.map X).real Rᶜ := by
      calc
        (μ.map X).real ((Lᶜ ∪ Hᶜ) ∪ Rᶜ) ≤
            (μ.map X).real (Lᶜ ∪ Hᶜ) + (μ.map X).real Rᶜ :=
          measureReal_union_le _ _
        _ ≤ ((μ.map X).real Lᶜ + (μ.map X).real Hᶜ) +
            (μ.map X).real Rᶜ := add_le_add_left (measureReal_union_le _ _) _
    _ ≤ (delta + μ.real
        (initializationActualStrictHighSourceTailEvent n r M tau highRadius)) +
        μ.real (outputBiasAbsTailEvent n r B) := by
      gcongr

#print axioms measureReal_map_initializationAdaptiveCutoffBandInitialBoundsEvent_compl_le_finiteRank

end

end MMNNTrain
