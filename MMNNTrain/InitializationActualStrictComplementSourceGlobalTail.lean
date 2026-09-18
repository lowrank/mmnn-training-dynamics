import MMNNTrain.InitializationActualStrictComplementSourceFiberMarkovTail
import MMNNTrain.InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport
import MMNNTrain.InitializationSourceHilbertJointMeasurability

/-!
Global transport of the strict-complement source Markov tail.

The fiber Markov estimate becomes an initialization statement once its
Hilbert--Schmidt hypothesis is imposed on a measurable event of the exposed
non-amplitude environment.  This file packages that measure-theoretic step
without conflating the environment event with a particular mesh certificate.
The remaining source-specific work is to prove the two explicit measurability
hypotheses and to charge this Hilbert--Schmidt event from the calibrated mesh
event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The environment-level Hilbert--Schmidt condition sufficient for the
strict-complement source Markov bound. -/
def initializationActualStrictComplementSourceHSEvent
    (n r M : ℕ) (tau rho : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  {e | euclideanBasisHilbertSchmidtNorm
    ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
      (Matrix.toEuclideanCLM (sourceActualCompressionStrictHighComplementMatrix
        (M := M) e tau))) ≤ rho}

/-- The tail event on an exposed environment/high pair and its strict
complement.  The source field depends on the environment and complement, not
on the exposed high amplitude. -/
def initializationActualStrictComplementSourceTailPairEvent
    (n r : ℕ) (radius : ℝ) :
    Set ((NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n) :=
  {p | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap p.1.1 p.2‖}

/-- The literal initialization event corresponding to the strict-complement
source tail. -/
def initializationActualStrictComplementSourceTailEvent
    (n r M : ℕ) (tau radius : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationActualStrictComplement (n := n) (r := r) M tau z)‖}

/-- A measurable environment-level Hilbert--Schmidt event transports the
dimension-free strict-complement Markov estimate to the literal
initialization source tail.  The first charge is exactly the failure
probability of that environment event; the second is the fiber Markov
charge. -/
theorem measure_initializationActualStrictComplementSourceTailEvent_le_of_hsEvent
    {n r M : ℕ} (hn : n ≠ 0) (tau rho : ℝ) {radius : ℝ} (hradius : 0 < radius)
    (hhs : MeasurableSet
      (initializationActualStrictComplementSourceHSEvent n r M tau rho)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r M tau radius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau)
        ((initializationActualStrictComplementSourceHSEvent n r M tau rho) ×ˢ Set.univ)ᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau
  let Y := initializationActualStrictComplement (n := n) (r := r) M tau
  let κ := initializationActualStrictEnvironmentHighComplementKernel n r M tau
  let E := initializationActualStrictComplementSourceHSEvent n r M tau rho ×ˢ Set.univ
  let S := initializationActualStrictComplementSourceTailPairEvent n r radius
  let κsource := initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    n r M tau
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsMarkovKernel κsource := by
    rw [κsource, initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau)
  let _ : IsMarkovKernel κ := by
    dsimp only [κ, initializationActualStrictEnvironmentHighComplementKernel]
    infer_instance
  have hconditional : HasCondDistrib Y X κ μ := by
    simpa only [μ, X, Y, κ] using
      initialization_actualStrictComplement_hasCondDistrib_given_environment_high hn M tau
  have hE : MeasurableSet E := by
    dsimp only [E]
    exact hhs.prod MeasurableSet.univ
  have hsourcePair : Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap p.1.1 p.2) :=
    measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hS : MeasurableSet S := by
    dsimp only [S, initializationActualStrictComplementSourceTailPairEvent]
    exact measurableSet_le measurable_const hsourcePair.norm
  have hkernel : ∀ x ∈ E, κ x {u | (x, u) ∈ S} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
    intro x hx
    change x.1 ∈ initializationActualStrictComplementSourceHSEvent n r M tau rho ∧
      x.2 ∈ Set.univ at hx
    simpa only [κ, S, initializationActualStrictComplementSourceTailPairEvent,
      Set.mem_setOf_eq] using
      initialization_actualStrictComplementSource_fiber_markov_tail_of_hs
        hn x.1 x.2 tau rho hradius hx.1
  simpa only [μ, X, Y, E, S, initializationActualStrictComplementSourceTailEvent,
    initializationActualStrictComplementSourceTailPairEvent,
    initializationActualStrictEnvironmentHigh, initializationActualStrictComplement,
    Set.preimage_setOf_eq] using
    HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hconditional hE hS hkernel

/-- Any raw good event implying the environment-level Hilbert--Schmidt
condition also controls the corresponding exposed-environment failure charge.
No invariance of the raw good event under high/complementary amplitudes is
needed: only the direct implication into the environment event is used. -/
theorem measure_map_initializationActualStrictEnvironmentHigh_hsEvent_compl_le
    {n r M : ℕ} (tau rho : ℝ) (G : Set (InitializationCoordinate n r → ℝ))
    (hhs : MeasurableSet
      (initializationActualStrictComplementSourceHSEvent n r M tau rho))
    (hgood : ∀ z ∈ G,
      nonAmplitudeEnvironmentTuple n r z ∈
        initializationActualStrictComplementSourceHSEvent n r M tau rho) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau)
      ((initializationActualStrictComplementSourceHSEvent n r M tau rho) ×ˢ Set.univ)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ := by
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau
  let E := initializationActualStrictComplementSourceHSEvent n r M tau rho ×ˢ Set.univ
  have hE : MeasurableSet E := hhs.prod MeasurableSet.univ
  have hX : Measurable X := measurable_initializationActualStrictEnvironmentHigh n r M tau
  rw [Measure.map_apply hX hE.compl]
  apply measure_mono
  rintro z hz hG
  exact hz ⟨hgood z hG, Set.mem_univ _⟩

/-- A raw high-probability event that implies the measurable strict
Hilbert--Schmidt condition gives a literal initialization tail bound.  This
is the economical bridge from a mesh certificate to the conditional Markov
tail: its first term is the raw good-event failure probability. -/
theorem measure_initializationActualStrictComplementSourceTailEvent_le_of_goodEvent
    {n r M : ℕ} (hn : n ≠ 0) (tau rho : ℝ) {radius : ℝ} (hradius : 0 < radius)
    (G : Set (InitializationCoordinate n r → ℝ))
    (hhs : MeasurableSet
      (initializationActualStrictComplementSourceHSEvent n r M tau rho))
    (hgood : ∀ z ∈ G,
      nonAmplitudeEnvironmentTuple n r z ∈
        initializationActualStrictComplementSourceHSEvent n r M tau rho) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r M tau radius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau radius) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau)
          ((initializationActualStrictComplementSourceHSEvent n r M tau rho) ×ˢ Set.univ)ᶜ +
          ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) :=
      measure_initializationActualStrictComplementSourceTailEvent_le_of_hsEvent
        hn tau rho hradius hhs
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ +
        ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) :=
      add_le_add_right
        (measure_map_initializationActualStrictEnvironmentHigh_hsEvent_compl_le
          tau rho G hhs hgood) _

/-- A real lower probability bound for a measurable event converts directly
to an extended-nonnegative complement charge.  This elementary conversion is
kept separate from the source-tail argument so calibrated event ledgers can
reuse it. -/
theorem measure_compl_le_of_measureReal_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Set Ω) (hG : MeasurableSet G) (b : ℝ)
    (hlower : 1 - b ≤ μ.real G) :
    μ Gᶜ ≤ ENNReal.ofReal b := by
  have hsum : μ.real G + μ.real Gᶜ = 1 := probReal_add_probReal_compl hG
  have hcomplement : μ.real Gᶜ ≤ b := by linarith
  calc
    μ Gᶜ = ENNReal.ofReal (μ Gᶜ).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hcomplement

end

end MMNNTrain
