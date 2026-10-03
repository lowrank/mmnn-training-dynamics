import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianLocalizedSchurCalibration
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetOperatorBound
import MMNNTrain.Initialization.Reference.InitializationFrozenHighScalarContinuity
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure

/-!
# Analytic-kernel environment shell for the strict frozen reference

The ordinary analytic curve-net event is the economical covariance event:
its deterministic net is union-bounded before the sample-adaptive post-kick
curve is selected, and it directly controls the new--new covariance kernel.
The mixed old--new event is instead tailored to the amplitude-renewal term.

This file pulls the direct event back to frozen environment/high pairs, proves
measurability, and supplies the empirical/population comparison and canonical
covariance bound.  A measurable lower-chord sub-shell remains a parameter so
that no measurability is silently assigned to the uncountable chord event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Frozen environment/high pairs whose reassembled sample belongs to the
adaptive-safe analytic covariance-net event. -/
def initializationPostKickStrictReferenceAnalyticKernelEnvironmentShell
    {n r : ℕ} (d L N : ℕ) (target : RealTrigPolynomial)
    (B A W H step epsilon expansion : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  initializationPostFirstKickStrictFrozenHighSampleMap ⁻¹'
    initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon

/-- The frozen analytic-kernel environment shell is Borel measurable. -/
theorem measurableSet_initializationPostKickStrictReferenceAnalyticKernelEnvironmentShell
    {n r : ℕ} (d L N : ℕ) (target : RealTrigPolynomial)
    (B A W H step epsilon expansion : ℝ) :
    MeasurableSet
      (initializationPostKickStrictReferenceAnalyticKernelEnvironmentShell
        (n := n) (r := r) d L N target B A W H step epsilon expansion) := by
  apply MeasurableSet.preimage
  · exact (measurableSet_fullEntryEvent n r B A W H).inter
      (measurableSet_initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (postKickAnalyticTaylorCoefficientGrid r d L
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion) step) epsilon).compl
  · exact continuous_initializationPostFirstKickStrictFrozenHighSampleMap.measurable

/-- Membership supplies the exact empirical/population comparison for the
frozen-reference candidate. -/
theorem norm_finiteSourceFeatureCovariance_strictReferenceCandidate_sub_population_le_of_mem_analyticKernelEnvironmentShell
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    {e : NonAmplitudeEnvironment n r} {high : InitialAmplitudeEuclideanSpace n}
    (heh : (e, high) ∈
      initializationPostKickStrictReferenceAnalyticKernelEnvironmentShell
        d L N target B A W H step epsilon expansion) :
    ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high) -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion
          (initializationPostFirstKickStrictFrozenHighSample e high))‖ ≤
      initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B A W H step epsilon target expansion := by
  let z := initializationPostFirstKickStrictFrozenHighSample e high
  have hnet : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon := heh
  rw [finiteSourceFeatureCovariance_postFirstKickStrictReferenceCandidate
    target hn]
  change ‖initializationPostFirstKickOutputFeatureCovariance target
      (etaKick n r expansion) z -
    postKickPopulationGaussianCovarianceOperator hr
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ _
  simpa only [initializationPostKickAnalyticCurveNetOperatorError] using
    norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet
      hn hr hN hB hA hW hH hstep hepsilon target expansion hreach hnet

/-- Intersect the measurable analytic-kernel shell with any measurable
lower-chord sub-shell.  This is the exact environment shell needed by the
localized Schur calibration. -/
def initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
    {n r : ℕ} (d L N : ℕ) (target : RealTrigPolynomial)
    (B A W H step epsilon expansion : ℝ)
    (lowerChordShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  initializationPostKickStrictReferenceAnalyticKernelEnvironmentShell
      d L N target B A W H step epsilon expansion ∩ lowerChordShell

theorem measurableSet_initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
    {n r : ℕ} (d L N : ℕ) (target : RealTrigPolynomial)
    (B A W H step epsilon expansion : ℝ)
    {lowerChordShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)}
    (hlowerChordShell : MeasurableSet lowerChordShell) :
    MeasurableSet
      (initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
        d L N target B A W H step epsilon expansion lowerChordShell) :=
  (measurableSet_initializationPostKickStrictReferenceAnalyticKernelEnvironmentShell
    d L N target B A W H step epsilon expansion).inter hlowerChordShell

/-- Exact canonical-headline covariance premise on the localized shell. -/
theorem finiteSourceFeatureCovariance_strictReferenceCandidate_le_one_div_64_on_localizedEnvironmentShell
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion ≤ step * L)
    (hlower : 0 < lower)
    (hgrowth : postKickPopulationGaussianCanonicalLowerChordThreshold r ≤ lower)
    (herror : initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B A W H step epsilon target expansion ≤ 1 / 128)
    {lowerChordShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)}
    (hlowerChord : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ lowerChordShell →
      initializationPostFirstKickStrictFrozenHighSample e high ∈
        initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
          n r target expansion lower) :
    ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
      (e, high) ∈
        initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
          d L N target B A W H step epsilon expansion lowerChordShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high)‖ ≤ 1 / 64 := by
  apply finiteSourceFeatureCovariance_strictReferenceCandidate_le_one_div_64_on_shell
    hr target expansion hlower hgrowth herror
  · intro e high heh
    exact hlowerChord e high heh.2
  · intro e high heh
    exact norm_finiteSourceFeatureCovariance_strictReferenceCandidate_sub_population_le_of_mem_analyticKernelEnvironmentShell
      hn hr hN target expansion hB hA hW hH hstep hepsilon hreach heh.1

/-- Generic tail transport for the localized environment shell.  Once a raw
initialization good event is shown to imply shell membership, no additional
probability argument is needed. -/
theorem measure_initializationActualStrictEnvironmentHigh_not_mem_localizedCovarianceShell_le_of_goodEvent
    {n r d L N M : ℕ} (target : RealTrigPolynomial)
    (B A W H step epsilon expansion tau : ℝ)
    (lowerChordShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (G : Set (InitializationCoordinate n r → ℝ)) {c : ENNReal}
    (hgood : ∀ z ∈ G,
      initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
        initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
          d L N target B A W H step epsilon expansion lowerChordShell)
    (hfailure :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) Gᶜ ≤ c) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      {z | initializationActualStrictEnvironmentHigh
        (n := n) (r := r) M tau z ∉
          initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
            d L N target B A W H step epsilon expansion lowerChordShell} ≤ c := by
  refine (measure_mono ?_).trans hfailure
  intro z hz
  show z ∉ G
  intro hzG
  exact hz (hgood z hzG)

end

end MMNNTrain
