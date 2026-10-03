import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetChordGoodEvent
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputTargetProjectionRelativeTail

/-!
# The analytic-net core good event

This event is the actual probabilistic intersection needed by the parametrix
route: adaptive covariance concentration, lower and upper post-kick chord
geometry, a lower residual shell, and a source-output cap that implies exact
relative target alignment.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The analytic-net/chord event intersected with the source-aligned lower
residual shell. -/
def initializationPostKickAnalyticCurveNetCoreGoodEvent
    (target : RealTrigPolynomial) (n r d L N : ℕ)
    (B A W H R step epsilon scoreRadius residualFloor sourceRadius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickAnalyticCurveNetChordGoodEvent
      target n r d L N B A W H R step epsilon scoreRadius ∩
    target.initializationSourceOutputTargetProjectionRelativeLowerShellEvent
      B A W H residualFloor sourceRadius

/-- Core-event membership exposes every geometric and alignment event used by
the concrete stopped-ball energy theorem. -/
theorem mem_initializationPostKickAnalyticCurveNetCoreGoodEvent
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    {B A W H R step epsilon scoreRadius residualFloor sourceRadius
      alpha expansion : ℝ}
    (hn : n ≠ 0) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hscoreRadius : 0 ≤ scoreRadius) (halpha : 0 ≤ alpha)
    (hsourceRadius : sourceRadius ≤ alpha * residualFloor)
    (hmargin : 0 ≤
      Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n r d L N B A W H R step epsilon scoreRadius residualFloor sourceRadius) :
    z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H R step epsilon ∧
      z ∈ initializationFullEntryResidualL2LowerShellEvent
        target B A W H residualFloor ∧
      z ∈ initialSourceOutputTargetProjectionRelativeEvent
        target (n := n) (r := r) alpha ∧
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
  have hchord := mem_initializationPostKickAnalyticCurveNetChordGoodEvent
    target hn hB hA hW hscoreRadius hmargin hz.1
  have hsource :=
    target.initializationSourceOutputTargetProjectionRelativeLowerShellEvent_subset
      hn B A W H residualFloor sourceRadius alpha halpha hsourceRadius hz.2
  exact ⟨hchord.1, hz.2.1, hsource, hchord.2.1, hchord.2.2⟩

/-- The core event pays exactly the analytic-net, score-small-ball,
lower-shell, and source-output Markov charges. -/
theorem measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H R step epsilon scoreRadius residualFloor sourceRadius
      scoreFailure shellFailure : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) (hsourceRadius : 0 < sourceRadius)
    (hscore :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤ scoreFailure)
    (hshell :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent
          target B A W H residualFloor)ᶜ ≤ shellFailure) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickAnalyticCurveNetFailureBudget n r d L N epsilon +
        scoreFailure + shellFailure + (1 / 3 : ℝ) / sourceRadius ^ 2) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (target.initializationPostKickAnalyticCurveNetCoreGoodEvent
          n r d L N B A W H R step epsilon scoreRadius residualFloor sourceRadius) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let chordGood := initializationPostKickAnalyticCurveNetChordGoodEvent
    target n r d L N B A W H R step epsilon scoreRadius
  let shell := initializationFullEntryResidualL2LowerShellEvent
    (n := n) (r := r) target B A W H residualFloor
  let baseFailure := fullEntryGaussianFailureBudget n r B A W H +
    postKickAnalyticCurveNetFailureBudget n r d L N epsilon + scoreFailure
  have hchord : 1 - baseFailure ≤ μ.real chordGood := by
    simpa only [μ, chordGood, baseFailure] using
      measureReal_initializationPostKickAnalyticCurveNetChordGoodEvent_lower
        target hn hr hN hB hA hW hH hepsilon hscore
  have hchordShell : 1 - (baseFailure + shellFailure) ≤
      μ.real (chordGood ∩ shell) := by
    have hinter := measureReal_inter_compl_lower_of_measure_le
      μ chordGood shellᶜ hchord (by simpa only [μ, shell] using hshell)
    calc
      1 - (baseFailure + shellFailure) = (1 - baseFailure) - shellFailure := by ring
      _ ≤ μ.real (chordGood ∩ (shellᶜ)ᶜ) := hinter
      _ = μ.real (chordGood ∩ shell) := by simp
  have haligned :=
    target.measureReal_good_inter_sourceOutputTargetProjectionRelativeLowerShellEvent_lower
      chordGood B A W H residualFloor sourceRadius hn hsourceRadius
        (by simpa only [μ, shell, baseFailure] using hchordShell)
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickAnalyticCurveNetFailureBudget n r d L N epsilon +
        scoreFailure + shellFailure + (1 / 3 : ℝ) / sourceRadius ^ 2) =
      1 - ((baseFailure + shellFailure) + (1 / 3 : ℝ) / sourceRadius ^ 2) := by
        simp only [baseFailure]
    _ ≤ μ.real
        (chordGood ∩
          target.initializationSourceOutputTargetProjectionRelativeLowerShellEvent
            B A W H residualFloor sourceRadius) := by
      simpa only [μ, chordGood, baseFailure] using haligned
    _ = _ := by rfl

end RealTrigPolynomial

end

end MMNNTrain
