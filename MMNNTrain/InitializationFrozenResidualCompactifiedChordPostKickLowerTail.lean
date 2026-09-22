import MMNNTrain.InitializationFrozenResidualCompactifiedChordExplicitScoreTail
import MMNNTrain.InitializationFullEntryCompactifiedHiddenChordEnergy

/-!
The first deterministic/probabilistic adapter after the explicit
compactified-chord score tail.

The score theorem controls one fixed compactified endpoint pair.  Intersecting
its strict lower-score event with full entry lets the existing exact first-kick
identity transfer that lower bound to the literal post-kick hidden chord.  The
complement costs only the two input tails.  Uniformization over the complete
endpoint chart remains a separate finite-net and regularity step.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Full entry together with a strict lower bound for the exact
compactified-chord kick-score energy at one fixed endpoint pair. -/
def initializationFrozenResidualCompactifiedChordScoreEntryGoodEvent
    (n r : ℕ) (B A W H : ℝ) (target : RealTrigPolynomial)
    (x y t : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    {z | t ^ 2 < ∑ i, (initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2}

/-- The literal post-first-kick compactified hidden-chord energy lower event
at one fixed endpoint pair. -/
def initializationPostFirstKickCompactifiedChordEnergyLowerEvent
    (n r : ℕ) (target : RealTrigPolynomial) (expansion x y lower : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | lower ≤ ∑ i, (hiddenCurveCompactifiedDividedDifference
    (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)) x y i) ^ 2}

/-- On full entry, a strict fixed-pair score lower bound transfers to the
literal post-kick compactified hidden-chord lower event. -/
theorem initializationFrozenResidualCompactifiedChordScoreEntryGoodEvent_subset_postKickEnergy
    {n r : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion x y t : ℝ) (hn : n ≠ 0)
    (hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (t ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) :
    initializationFrozenResidualCompactifiedChordScoreEntryGoodEvent
        n r B A W H target x y t ⊆
      initializationPostFirstKickCompactifiedChordEnergyLowerEvent n r target expansion x y
        ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (t ^ 2) -
          Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2) := by
  intro z hz
  rcases hz with ⟨hentry, hscore⟩
  exact fullEntryEvent_compactifiedScoreEnergy_lower B A W H z hentry
    target.continuous_eval hn expansion x y (t ^ 2) (sq_nonneg t)
    hscore.le hmargin

/-- The post-kick fixed-pair lower-energy failure is charged by the full-entry
failure and the corresponding compactified-score small-ball tail. -/
theorem measure_initializationPostFirstKickCompactifiedChordEnergyLowerEvent_compl_le
    {n r : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion x y t : ℝ) (hn : n ≠ 0)
    {entryFailure scoreFailure : ℝ≥0∞}
    (hentryTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hscoreTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
            t ^ 2} ≤ scoreFailure)
    (hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (t ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationPostFirstKickCompactifiedChordEnergyLowerEvent n r target expansion x y
          ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (t ^ 2) -
            Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2))ᶜ ≤
      entryFailure + scoreFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationFrozenResidualCompactifiedChordScoreEntryGoodEvent
    n r B A W H target x y t
  let post := initializationPostFirstKickCompactifiedChordEnergyLowerEvent
    n r target expansion x y
      ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (t ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2)
  let small : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∑ i, (initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤ t ^ 2}
  have hgoodPost : good ⊆ post := by
    simpa only [good, post] using
      initializationFrozenResidualCompactifiedChordScoreEntryGoodEvent_subset_postKickEnergy
        B A W H target expansion x y t hn hmargin
  have hgoodCompl : goodᶜ ⊆ (fullEntryEvent n r B A W H)ᶜ ∪ small := by
    intro z hz
    by_cases he : z ∈ fullEntryEvent n r B A W H
    · right
      change ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤ t ^ 2
      by_contra hs
      apply hz
      exact ⟨he, lt_of_not_ge hs⟩
    · exact Or.inl he
  calc
    μ postᶜ ≤ μ goodᶜ := measure_mono (compl_subset_compl.mpr hgoodPost)
    _ ≤ μ ((fullEntryEvent n r B A W H)ᶜ ∪ small) := measure_mono hgoodCompl
    _ ≤ μ (fullEntryEvent n r B A W H)ᶜ + μ small := measure_union_le _ _
    _ ≤ entryFailure + scoreFailure := add_le_add hentryTail hscoreTail

end

end MMNNTrain
