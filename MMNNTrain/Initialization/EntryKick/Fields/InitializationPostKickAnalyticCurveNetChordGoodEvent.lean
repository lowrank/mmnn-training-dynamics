import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetGoodEvent
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickLower
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickUpper
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
# Analytic-net event with concrete post-kick chord geometry

Intersecting the analytic curve-net event with the complement of the exact
score small-ball event simultaneously supplies the lower post-kick chord.
The upper chord is deterministic on the full-entry part of the net event, so
it incurs no additional probability charge.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The adaptive covariance net together with the exact-score event that
forces the post-kick chord lower bound. -/
def initializationPostKickAnalyticCurveNetChordGoodEvent
    (target : RealTrigPolynomial) (n r d L N : ℕ)
    (B A W H R step epsilon scoreRadius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H R step epsilon ∩
    (compactifiedExactScoreEndpointSmallEvent target scoreRadius)ᶜ

/-- Membership yields the net certificate and both literal compactified-chord
events, with the manuscript lower and upper constants displayed explicitly. -/
theorem mem_initializationPostKickAnalyticCurveNetChordGoodEvent
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    {B A W H R step epsilon scoreRadius expansion : ℝ}
    (hn : n ≠ 0) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hscoreRadius : 0 ≤ scoreRadius)
    (hmargin : 0 ≤
      Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickAnalyticCurveNetChordGoodEvent
      target n r d L N B A W H R step epsilon scoreRadius) :
    z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H R step epsilon ∧
      z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
        n r target expansion
          ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
            Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2) ∧
      z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
        n r target expansion
          (Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) +
            Real.sqrt (r : ℝ) * |expansion| *
              Real.sqrt (fullEntryCompactifiedExactScoreEnergyUpper
                n r B A W target)) := by
  have hzNet := hz.1
  have hzFull := (mem_initializationPostKickAnalyticCurveNetGoodEvent hzNet).1
  refine ⟨hzNet, ?_, ?_⟩
  · exact fullEntryEvent_inter_compl_compactifiedExactScoreEndpointSmallEvent_subset_postKickUniform
      B A W H target expansion scoreRadius hn hscoreRadius hmargin ⟨hzFull, hz.2⟩
  · exact fullEntryEvent_subset_postFirstKickCompactifiedChordUniformNormUpperEvent
      B A W H hB hA hW target hn expansion hzFull

/-- The combined event pays the analytic-net charge plus exactly one
exact-score small-ball charge; full entry is not charged twice. -/
theorem measureReal_initializationPostKickAnalyticCurveNetChordGoodEvent_lower
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H R step epsilon scoreRadius scoreFailure : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon)
    (hscore :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤ scoreFailure) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickAnalyticCurveNetFailureBudget n r d L N epsilon + scoreFailure) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickAnalyticCurveNetChordGoodEvent
          target n r d L N B A W H R step epsilon scoreRadius) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let netGood := initializationPostKickAnalyticCurveNetGoodEvent
    n r d L N B A W H R step epsilon
  let scoreBad := compactifiedExactScoreEndpointSmallEvent
    (n := n) (r := r) target scoreRadius
  have hnet : 1 - (fullEntryGaussianFailureBudget n r B A W H +
      postKickAnalyticCurveNetFailureBudget n r d L N epsilon) ≤
      μ.real netGood := by
    simpa only [μ, netGood] using
      measureReal_initializationPostKickAnalyticCurveNetGoodEvent_lower
        hn hr hN hB hA hW hH hepsilon
  have hinter := measureReal_inter_compl_lower_of_measure_le
    μ netGood scoreBad hnet (by simpa only [μ, scoreBad] using hscore)
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickAnalyticCurveNetFailureBudget n r d L N epsilon + scoreFailure) =
        (1 - (fullEntryGaussianFailureBudget n r B A W H +
          postKickAnalyticCurveNetFailureBudget n r d L N epsilon)) -
            scoreFailure := by ring
    _ ≤ μ.real (netGood ∩ scoreBadᶜ) := hinter
    _ = _ := by rfl

end

end MMNNTrain
