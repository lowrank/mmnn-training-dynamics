import MMNNTrain.Model.Operators.FiniteSourceRidgeQuadraticSpectral
import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementCovarianceResolventFiber
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport

/-!
Global integration for strict-complement covariance-resolvent energy tails.

The fiberwise Chernoff estimate is already uniform once a trace bound is
given.  This module isolates the only further measure-theoretic requirement:
measurability of the energy as a function of the exposed environment/high pair
and complementary amplitude.  It does not claim that a particular candidate
satisfies that measurability premise.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The ridge-energy event on an exposed environment/high pair and a strict
complementary source vector. -/
def initializationActualStrictComplementCovarianceResolventEnergyPairEvent
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (mu : ℝ) (hmu : 0 < mu) (threshold : ℝ) :
    Set ((NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n) :=
  {p | threshold ≤ inner ℝ
    (finiteRankCovarianceResolvent (T p.1.1 p.1.2) mu hmu (T p.1.1 p.1.2 p.2))
    (T p.1.1 p.1.2 p.2)}

/-- The literal initialization event obtained by inserting the measurable
strict high/complement amplitude pair into the ridge-energy pair event. -/
def initializationActualStrictComplementCovarianceResolventEnergyEvent
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (tau mu : ℝ) (hmu : 0 < mu) (threshold : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z,
    initializationActualStrictComplement (n := n) (r := r) M tau z) ∈
      initializationActualStrictComplementCovarianceResolventEnergyPairEvent
        T mu hmu threshold}

/-- A uniform projected-trace half-domain transports the strict-complement
fiber tail to the literal initialization event, provided its pair energy is
measurable. -/
theorem measure_initializationActualStrictComplementCovarianceResolventEnergyEvent_le_exp
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (tau : ℝ) {mu : ℝ} (hmu : 0 < mu) (threshold c traceBound : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (hmeasurable : Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      inner ℝ (finiteRankCovarianceResolvent (T p.1.1 p.1.2) mu hmu
        (T p.1.1 p.1.2 p.2)) (T p.1.1 p.1.2 p.2)))
    (htraceBound : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      (finiteSourceCovarianceResolventQuadraticMatrix (T e high)
        ((T e high).comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) mu hmu).trace ≤
        traceBound)
    (htraceHalf : c * traceBound / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent
        (M := M) T tau mu hmu threshold) ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * traceBound / 3)) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau
  let Y := initializationActualStrictComplement (n := n) (r := r) M tau
  let κ := initializationActualStrictEnvironmentHighComplementKernel n r M tau
  let S := initializationActualStrictComplementCovarianceResolventEnergyPairEvent
    T mu hmu threshold
  let _ : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M tau) := by
    unfold initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau)
  let _ : IsSFiniteKernel
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
          n r M tau).snd) := by
    infer_instance
  let _ : IsMarkovKernel κ := by
    dsimp only [κ, initializationActualStrictEnvironmentHighComplementKernel]
    infer_instance
  have hconditional : HasCondDistrib Y X κ P := by
    simpa only [P, X, Y, κ] using
      initialization_actualStrictComplement_hasCondDistrib_given_environment_high hn M tau
  have hS : MeasurableSet S := by
    dsimp only [S, initializationActualStrictComplementCovarianceResolventEnergyPairEvent]
    exact measurableSet_le measurable_const hmeasurable
  have hkernel : ∀ x ∈ (Set.univ : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)),
      κ x {u | (x, u) ∈ S} ≤
        ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * traceBound / 3)) := by
    intro x _
    simpa only [κ, S, initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
      initializationActualStrictComplementFiberEnergyKernelMass,
      initializationActualStrictComplementFiberEnergyEvent, Set.mem_setOf_eq] using
      initialization_actualStrictComplement_covarianceResolventEnergy_fiber_exp_trace
        (T x.1 x.2) x.1 x.2 tau hmu threshold c traceBound hn hc
        (htraceBound x.1 x.2) htraceHalf
  simpa only [P, X, Y, S,
    initializationActualStrictComplementCovarianceResolventEnergyEvent,
    initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
    Set.mem_setOf_eq, Set.preimage_setOf_eq, Set.compl_univ, measure_empty, zero_add] using
    HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hconditional MeasurableSet.univ hS hkernel

/-- Global strict-complement Gaussian quadratic concentration with separate
uniform bounds for the largest spectral coordinate and the trace.  This is
the measurable conditional-fiber form needed by the sharp entry-energy
argument: localization may drive `eigenvalueBound` to zero while
`traceBound` remains bounded. -/
theorem measure_initializationActualStrictComplementCovarianceResolventEnergyEvent_le_exp_of_eigenvalueBound
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (tau : ℝ) {mu : ℝ} (hmu : 0 < mu)
    (threshold c eigenvalueBound traceBound : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (hmeasurable : Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      inner ℝ (finiteRankCovarianceResolvent (T p.1.1 p.1.2) mu hmu
        (T p.1.1 p.1.2 p.2)) (T p.1.1 p.1.2 p.2)))
    (heigenvalue : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n) (k : Fin n),
      (initializationActualStrictComplementSourceSpectralDiagonalization
        (M := M) (T e high) e tau hmu hn).eigenvalue k ≤ eigenvalueBound)
    (hhalf : c * eigenvalueBound / 3 ≤ 1 / 2)
    (htraceBound : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      (finiteSourceCovarianceResolventQuadraticMatrix (T e high)
        ((T e high).comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) mu hmu).trace ≤
        traceBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent
        (M := M) T tau mu hmu threshold) ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * traceBound / 3)) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau
  let Y := initializationActualStrictComplement (n := n) (r := r) M tau
  let κ := initializationActualStrictEnvironmentHighComplementKernel n r M tau
  let S := initializationActualStrictComplementCovarianceResolventEnergyPairEvent
    T mu hmu threshold
  let _ : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M tau) := by
    unfold initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau)
  let _ : IsSFiniteKernel
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
          n r M tau).snd) := by
    infer_instance
  let _ : IsMarkovKernel κ := by
    dsimp only [κ, initializationActualStrictEnvironmentHighComplementKernel]
    infer_instance
  have hconditional : HasCondDistrib Y X κ P := by
    simpa only [P, X, Y, κ] using
      initialization_actualStrictComplement_hasCondDistrib_given_environment_high hn M tau
  have hS : MeasurableSet S := by
    dsimp only [S, initializationActualStrictComplementCovarianceResolventEnergyPairEvent]
    exact measurableSet_le measurable_const hmeasurable
  have hkernel : ∀ x ∈ (Set.univ : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)),
      κ x {u | (x, u) ∈ S} ≤
        ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * traceBound / 3)) := by
    intro x _
    simpa only [κ, S, initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
      initializationActualStrictComplementFiberEnergyKernelMass,
      initializationActualStrictComplementFiberEnergyEvent, Set.mem_setOf_eq] using
      initialization_actualStrictComplement_covarianceResolventEnergy_fiber_exp_trace_of_eigenvalueBound
        (T x.1 x.2) x.1 x.2 tau hmu threshold c eigenvalueBound traceBound hn hc
        (heigenvalue x.1 x.2) hhalf (htraceBound x.1 x.2)
  simpa only [P, X, Y, S,
    initializationActualStrictComplementCovarianceResolventEnergyEvent,
    initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
    Set.mem_setOf_eq, Set.preimage_setOf_eq, Set.compl_univ, measure_empty, zero_add] using
    HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hconditional MeasurableSet.univ hS hkernel

/-- Localized global concentration on a measurable exposed
environment/high event.  Only fibers in `A` require spectral and trace
bounds, and the conclusion charges the joint event rather than the
complement of `A`.  This is the correct form when shell membership of the
frozen reference is known only on a comparison-good event. -/
theorem measure_initializationActualStrictComplementCovarianceResolventEnergyEvent_inter_environmentHigh_le_exp_of_eigenvalueBound
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (tau : ℝ) {mu : ℝ} (hmu : 0 < mu)
    (threshold c eigenvalueBound traceBound : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hmeasurable : Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      inner ℝ (finiteRankCovarianceResolvent (T p.1.1 p.1.2) mu hmu
        (T p.1.1 p.1.2 p.2)) (T p.1.1 p.1.2 p.2)))
    (heigenvalue : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ A → ∀ k : Fin n,
      (initializationActualStrictComplementSourceSpectralDiagonalization
        (M := M) (T e high) e tau hmu hn).eigenvalue k ≤ eigenvalueBound)
    (hhalf : c * eigenvalueBound / 3 ≤ 1 / 8)
    (htraceBound : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ A →
      (finiteSourceCovarianceResolventQuadraticMatrix (T e high)
        ((T e high).comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) mu hmu).trace ≤
        traceBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent
          (M := M) T tau mu hmu threshold ∩
        {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}) ≤
      ENNReal.ofReal
        (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * traceBound)) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau
  let Y := initializationActualStrictComplement (n := n) (r := r) M tau
  let κ := initializationActualStrictEnvironmentHighComplementKernel n r M tau
  let S := initializationActualStrictComplementCovarianceResolventEnergyPairEvent
    T mu hmu threshold
  let SA := S ∩ (A ×ˢ (Set.univ : Set (InitialAmplitudeEuclideanSpace n)))
  let q := ENNReal.ofReal
    (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * traceBound))
  let _ : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M tau) := by
    unfold initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau)
  let _ : IsSFiniteKernel
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
          n r M tau).snd) := by
    infer_instance
  let _ : IsMarkovKernel κ := by
    dsimp only [κ, initializationActualStrictEnvironmentHighComplementKernel]
    infer_instance
  have hconditional : HasCondDistrib Y X κ P := by
    simpa only [P, X, Y, κ] using
      initialization_actualStrictComplement_hasCondDistrib_given_environment_high hn M tau
  have hS : MeasurableSet S := by
    dsimp only [S, initializationActualStrictComplementCovarianceResolventEnergyPairEvent]
    exact measurableSet_le measurable_const hmeasurable
  have hSA : MeasurableSet SA := hS.inter (hA.prod MeasurableSet.univ)
  have hkernel : ∀ x ∈ (Set.univ : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)),
      κ x {u | (x, u) ∈ SA} ≤ q := by
    intro x _
    rcases x with ⟨e, high⟩
    by_cases hx : (e, high) ∈ A
    · have htail :=
        initialization_actualStrictComplement_covarianceResolventEnergy_fiber_exp_trace_of_eigenvalueBound_eighth
          (T e high) e high tau hmu threshold c eigenvalueBound traceBound hn hc
          (heigenvalue e high hx) hhalf (htraceBound e high hx)
      have hfiber : {u | ((e, high), u) ∈ SA} =
          initializationActualStrictComplementFiberEnergyEvent (T e high) hmu threshold := by
        ext u
        simp only [SA, S,
          initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
          initializationActualStrictComplementFiberEnergyEvent,
          Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, hx, and_true,
          Set.mem_setOf_eq]
      rw [hfiber]
      simpa only [κ, q, initializationActualStrictComplementFiberEnergyKernelMass] using htail
    · have hempty : {u | ((e, high), u) ∈ SA} = ∅ := by
        ext u
        simp only [SA, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hx h.2
      rw [hempty, measure_empty]
      exact bot_le
  have htail :=
    HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hconditional MeasurableSet.univ hSA hkernel
  have hevent : (fun ω ↦ (X ω, Y ω)) ⁻¹' SA =
      initializationActualStrictComplementCovarianceResolventEnergyEvent
          (M := M) T tau mu hmu threshold ∩ {z | X z ∈ A} := by
    ext z
    simp only [SA, S, X, Y,
      initializationActualStrictComplementCovarianceResolventEnergyEvent,
      initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
      Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_setOf_eq]
  rw [hevent] at htail
  simpa only [P, X, q, Set.compl_univ, measure_empty, zero_add] using htail

end

end MMNNTrain
