import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickStrictProjectionAnalyticKernelEvent
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualOffsetL2FullEntry

/-!
# Measurable shell for strict-projection compactified chord stability

The shell uses only finite/full-entry information and two measurable source
norm bounds.  On it, the exact compactified-score argument gives a uniform
post-kick chord-vector comparison, including diagonal derivatives.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

def initializationPostKickStrictProjectionChordDistanceGoodEvent
    (n r M : ℕ) (B A W entryH tau highRadius complementRadius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (fullEntryEvent n r B A W entryH ∩
    (initializationActualStrictHighSourceTailEvent
      n r M tau highRadius)ᶜ) ∩
    (initializationActualStrictComplementSourceTailEvent
      n r M tau complementRadius)ᶜ

theorem measure_initializationPostKickStrictProjectionChordDistanceGoodEvent_compl_le
    {n r M : ℕ} (B A W entryH tau highRadius complementRadius : ℝ)
    {entryFailure highFailure complementFailure : ENNReal}
    (hentry : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W entryH)ᶜ ≤ entryFailure)
    (hhigh : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent
          n r M tau highRadius) ≤ highFailure)
    (hcomplement : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent
          n r M tau complementRadius) ≤ complementFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationPostKickStrictProjectionChordDistanceGoodEvent
        n r M B A W entryH tau highRadius complementRadius)ᶜ ≤
      entryFailure + highFailure + complementFailure := by
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let entry := fullEntryEvent n r B A W entryH
  let high := initializationActualStrictHighSourceTailEvent n r M tau highRadius
  let comp := initializationActualStrictComplementSourceTailEvent
    n r M tau complementRadius
  have hsubset : ((entry ∩ highᶜ) ∩ compᶜ)ᶜ ⊆ entryᶜ ∪ high ∪ comp := by
    intro z hz
    by_cases he : z ∈ entry
    · by_cases hh : z ∈ high
      · exact Or.inl (Or.inr hh)
      · by_cases hc : z ∈ comp
        · exact Or.inr hc
        · exact False.elim (hz ⟨⟨he, hh⟩, hc⟩)
    · exact Or.inl (Or.inl he)
  calc
    mu ((entry ∩ highᶜ) ∩ compᶜ)ᶜ ≤ mu (entryᶜ ∪ high ∪ comp) :=
      measure_mono hsubset
    _ ≤ mu entryᶜ + mu high + mu comp := by
      exact (measure_union_le _ _).trans <| add_le_add_left (measure_union_le _ _) _
    _ ≤ entryFailure + highFailure + complementFailure := by gcongr

/-- Membership supplies the exact uniform compactified chord distance used by
the lower-chord transport theorem. -/
theorem norm_postFirstKickCompactifiedChord_sub_actualStrictFrozenHigh_le_of_mem_distanceGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) {B A W entryH tau highRadius complementRadius : ℝ}
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionChordDistanceGoodEvent
      n r M B A W entryH tau highRadius complementRadius)
    (x y : ℝ) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector
        (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) x y -
      hiddenCurveCompactifiedDividedDifferenceEuclideanVector
        (decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample
            (initializationActualStrictEnvironmentHigh
              (n := n) (r := r) M tau z).1
            (initializationActualStrictEnvironmentHigh
              (n := n) (r := r) M tau z).2)).1
        (simultaneousStep
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (initializationActualStrictEnvironmentHigh
                (n := n) (r := r) M tau z).1
              (initializationActualStrictEnvironmentHigh
                (n := n) (r := r) M tau z).2)).2
          (populationGradient
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).1
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).2)).1
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).1
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).2)).2 target.eval)
          (etaKick n r expansion)) x y‖ ≤
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) := by
  have hentry := hz.1.1
  have hfrequency :=
    fullEntryEvent_initializationPostFirstKickAnalyticFrequency_abs_le_one
      B A W entryH z hentry
  apply norm_postFirstKickCompactifiedChord_sub_actualStrictFrozenHigh_le_of_sourceL2_bounds
    target hn tau expansion z hfrequency
    (B + target.coefficientSum) highRadius complementRadius
  · exact add_nonneg hB target.coefficientSum_nonneg
  · exact hhighRadius
  · exact hcomplementRadius
  · exact target.norm_initialResidualOffsetL2_le_fullEntry B A W entryH z hentry
  · have hh := hz.1.2
    change ¬ highRadius ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ at hh
    exact (lt_of_not_ge hh).le
  · have hc := hz.2
    change ¬ complementRadius ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at hc
    exact (lt_of_not_ge hc).le

end

end MMNNTrain
