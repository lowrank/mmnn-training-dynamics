import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedExactScoreFiniteNetTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedHiddenChordEnergy

/-!
# Uniform post-kick lower chord from the exact-score endpoint event

The complement of the endpoint small-score event says that every compactified endpoint has
large exact score.  On full entry, the existing deterministic first-kick identity transfers
this simultaneous lower bound to the literal post-kick compactified hidden curve.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Uniform lower compactified-chord energy for the literal hidden curve after the first kick. -/
def initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
    (n r : ℕ) (target : RealTrigPolynomial) (expansion lower : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ k : CompactifiedChordEndpoint,
    lower ≤ ∑ i, (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)) k.1.1 k.1.2 i) ^ 2}

/-- The event's squared-energy statement is exactly the lower compactified-chord norm
bound used in the manuscript shell.  This is the deterministic handoff to the geometric
form; the shell's upper chord and higher-derivative bounds are separate inputs. -/
theorem norm_hiddenCurveCompactifiedDividedDifference_ge_of_mem_postKickUniform
    {n r : ℕ} {target : RealTrigPolynomial} {expansion lower : ℝ}
    (hlower : 0 ≤ lower) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower) (k : CompactifiedChordEndpoint) :
    Real.sqrt lower ≤
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) k.1.1 k.1.2‖ := by
  rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
  exact Real.sqrt_le_sqrt (hz k)

/-- The same lower bound after the manuscript's `sqrt r` normalization. -/
theorem normalized_norm_hiddenCurveCompactifiedDividedDifference_ge_of_mem_postKickUniform
    {n r : ℕ} (hr : r ≠ 0) {target : RealTrigPolynomial} {expansion lower : ℝ}
    (hlower : 0 ≤ lower) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower) (k : CompactifiedChordEndpoint) :
    Real.sqrt lower / Real.sqrt (r : ℝ) ≤
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) k.1.1 k.1.2‖ / Real.sqrt (r : ℝ) := by
  have hrpos : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hr))
  exact (div_le_div_iff_of_pos_right hrpos).2
    (norm_hiddenCurveCompactifiedDividedDifference_ge_of_mem_postKickUniform hlower hz k)

/-- Transfer separately controlled initialized chords and exact-score norms
to lower post-kick chord energy, without the entrywise `n * H` loss. -/
theorem postFirstKickCompactifiedChordUniformEnergyLower_of_initial_and_score
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (expansion initialUpper scoreLower : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (hinitial : ∀ k : CompactifiedChordEndpoint,
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 k.1.1 k.1.2‖ ≤ initialUpper)
    (hscore : ∀ k : CompactifiedChordEndpoint,
      scoreLower ≤ ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        k.1.1 k.1.2‖)
    (hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * scoreLower - initialUpper) :
    z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target
      expansion ((Real.sqrt (r : ℝ) * |expansion| * scoreLower - initialUpper) ^ 2) := by
  intro k
  have hpost :=
    initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_ge_score_sub
      z target.continuous_eval hn expansion k.1.1 k.1.2 hfrequency
  have hscaled := mul_le_mul_of_nonneg_left (hscore k)
    (mul_nonneg (Real.sqrt_nonneg (r : ℝ)) (abs_nonneg expansion))
  have hnorm : Real.sqrt (r : ℝ) * |expansion| * scoreLower - initialUpper ≤
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) k.1.1 k.1.2‖ := by
    linarith [hinitial k]
  have hsquared := (sq_le_sq₀ hmargin (norm_nonneg _)).2 hnorm
  rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsquared
  exact hsquared

#print axioms postFirstKickCompactifiedChordUniformEnergyLower_of_initial_and_score

/-- Full entry and failure of the endpoint small-score event imply the uniform post-kick
compactified-chord lower bound. -/
theorem fullEntryEvent_inter_compl_compactifiedExactScoreEndpointSmallEvent_subset_postKickUniform
    {n r : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial) (expansion u : ℝ)
    (hn : n ≠ 0) (hu : 0 ≤ u)
    (hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) :
    fullEntryEvent n r B A W H ∩ (compactifiedExactScoreEndpointSmallEvent target u)ᶜ ⊆
      initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target expansion
        ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
          Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2) := by
  intro z hz
  have hfrequency := decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
    z (basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz.1))
  apply postFirstKickCompactifiedChordUniformEnergyLower_of_initial_and_score
    z target hn expansion _ (Real.sqrt (u ^ 2)) hfrequency
  · intro k
    rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
    exact Real.sqrt_le_sqrt
      (fullEntryEvent_sum_sq_decoded_hiddenCoordinateCompactifiedChord_le B A W H z hz.1
        k.1.1 k.1.2)
  · intro k
    rw [Real.sqrt_sq hu]
    exact (lt_of_not_ge fun hk ↦ hz.2 ⟨k, hk⟩).le
  · exact hmargin

/-- The uniform post-kick lower-chord failure costs only full-entry failure and the already
proved compactified exact-score endpoint small-ball probability. -/
theorem measure_initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent_compl_le
    {n r : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial) (expansion u : ℝ)
    (hn : n ≠ 0) (hu : 0 ≤ u) {entryFailure scoreFailure : ℝ≥0∞}
    (hentryTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hscoreTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target u) ≤ scoreFailure)
    (hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
          n r target expansion
            ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
              Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2))ᶜ ≤
      entryFailure + scoreFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F := fullEntryEvent n r B A W H
  let S : Set (InitializationCoordinate n r → ℝ) :=
    compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u
  let P := initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
    n r target expansion
      ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2)
  have hsubset : F ∩ Sᶜ ⊆ P := by
    simpa only [F, S, P] using
      fullEntryEvent_inter_compl_compactifiedExactScoreEndpointSmallEvent_subset_postKickUniform
        B A W H target expansion u hn hu hmargin
  have hcompl : Pᶜ ⊆ Fᶜ ∪ S := by
    intro z hz
    by_cases hF : z ∈ F
    · by_cases hS : z ∈ S
      · exact Or.inr hS
      · exact False.elim (hz (hsubset ⟨hF, hS⟩))
    · exact Or.inl hF
  calc
    μ Pᶜ ≤ μ (Fᶜ ∪ S) := measure_mono hcompl
    _ ≤ μ Fᶜ + μ S := measure_union_le _ _
    _ ≤ entryFailure + scoreFailure := add_le_add hentryTail hscoreTail

end

end MMNNTrain
