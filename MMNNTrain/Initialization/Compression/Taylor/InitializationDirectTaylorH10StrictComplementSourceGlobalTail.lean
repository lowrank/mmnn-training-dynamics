import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10CauchyEnvelope
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10SourceL2ScoreTail
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10StrictHighSourceTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHilbertJointMeasurability

set_option maxHeartbeats 2000000

/-!
Global source tails for the direct-Taylor `H^10` strict complement.

The native strict-complement conditional law has a rank-effective source-`L²`
Markov tail.  On the pulled-back Cauchy environment event its analytic
remainder is uniformly bounded, so the generic pair-event transport makes
that fiber tail an initialization statement.  The final corollary combines
it with the deterministic high-plus-complement split; it leaves the Cauchy
environment failure as a deliberately named charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The exposed environment/high and complement event for the literal
direct-Taylor strict-complement source `L²` tail. -/
def initializationDirectTaylorH10StrictComplementSourceTailPairEvent
    (n r : ℕ) (radius : ℝ) :
    Set ((NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n) :=
  {p | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap p.1.1 p.2‖}

/-- The direct-Taylor strict-complement source tail is globally controlled by
the failure of the pulled-back Cauchy environment event and its explicit
rank-effective Cauchy Markov charge. -/
theorem measure_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_of_cauchyEnvironment
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W tau : ℝ)
    (hn : n ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau radius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        ((initializationDirectTaylorH10CauchyEnvironmentEvent
          n r N nodeBound energyBound biasBound ε W) ×ˢ Set.univ)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound ε W M) ^ 2 / radius ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationDirectTaylorH10StrictEnvironmentHigh n r M tau
  let Y := initializationDirectTaylorH10StrictComplement n r M tau
  let κ := initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau
  let E : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    (initializationDirectTaylorH10CauchyEnvironmentEvent
    n r N nodeBound energyBound biasBound ε W) ×ˢ Set.univ
  let S := initializationDirectTaylorH10StrictComplementSourceTailPairEvent n r radius
  let κsource := initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
    n r M tau
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel κsource := by
    change IsMarkovKernel
      (initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
        n r M tau)
    rw [initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceDirectTaylorH10StrictProjectedAmplitudePair n r M tau)
  let _ : IsMarkovKernel κ := by
    dsimp only [κ, initializationDirectTaylorH10StrictEnvironmentHighComplementKernel]
    infer_instance
  have hconditional : HasCondDistrib Y X κ μ := by
    exact initialization_directTaylorH10StrictComplement_hasCondDistrib_given_environment_high
      hn M tau
  have hE : MeasurableSet E := by
    dsimp only [E]
    exact (measurableSet_initializationDirectTaylorH10CauchyEnvironmentEvent
      n r N nodeBound energyBound biasBound ε W).prod MeasurableSet.univ
  have hS : MeasurableSet S := by
    dsimp only [S, initializationDirectTaylorH10StrictComplementSourceTailPairEvent]
    apply measurableSet_le measurable_const
    exact (measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).norm
  have hkernel : ∀ p ∈ E, κ p {u | (p, u) ∈ S} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound ε W M) ^ 2 / radius ^ 2) := by
    intro p hp
    change p.1 ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
      n r N nodeBound energyBound biasBound ε W ∧ p.2 ∈ Set.univ at hp
    calc
      κ p {u | (p, u) ∈ S} ≤
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm p.1 M hM) ^ 2 /
              radius ^ 2) := by
        change κ p {u | radius ≤
          ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap p.1 u‖} ≤ _
        exact initialization_directTaylorH10StrictComplement_sourceL2_fiber_markov_tail
          hn p.1 p.2 tau hM htau hradius
      _ ≤ ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound ε W M) ^ 2 / radius ^ 2) :=
        initializationDirectTaylorH10CauchyEnvironmentEvent_markovCharge_le
          N nodeBound energyBound biasBound ε W tau p.1 hN hp.1 hM htau hradius
  change μ ((fun z => (X z, Y z)) ⁻¹' S) ≤ μ.map X Eᶜ + _
  exact HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
    hconditional hE hS hkernel

/-- The strict-high source tail at a split radius is bounded by the full
source tail, the pulled-back Cauchy-environment failure, and the explicit
direct-Taylor strict-complement Cauchy Markov charge. -/
theorem measure_initializationDirectTaylorH10StrictHighSourceTailEvent_le_of_cauchyEnvironment
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W tau : ℝ)
    (hn : n ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    (fullRadius : ℝ) {complementRadius : ℝ} (hcomplementRadius : 0 < complementRadius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau
        (fullRadius + complementRadius)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        ((initializationDirectTaylorH10CauchyEnvironmentEvent
          n r N nodeBound energyBound biasBound ε W) ×ˢ Set.univ)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope
              n r N energyBound ε W M) ^ 2 / complementRadius ^ 2) := by
  have htail := by
    exact
      measure_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_of_cauchyEnvironment
        (n := n) (r := r) (M := M)
        N nodeBound energyBound biasBound ε W tau hn hN hM htau hcomplementRadius
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau
          (fullRadius + complementRadius)) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictComplementSourceTailEvent
            n r M tau complementRadius) :=
      measure_initializationDirectTaylorH10StrictHighSourceTailEvent_le
        tau fullRadius complementRadius
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
          ((initializationDirectTaylorH10CauchyEnvironmentEvent
            n r N nodeBound energyBound biasBound ε W) ×ˢ Set.univ)ᶜ +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              initializationDirectTaylorH10CauchyRemainderEnvelope
                n r N energyBound ε W M) ^ 2 / complementRadius ^ 2) :=
      by simpa only [add_assoc] using
        add_le_add_right htail
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius))

end

end MMNNTrain
