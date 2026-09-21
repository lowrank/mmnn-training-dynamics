import MMNNTrain.FiniteSourceRidgeQuadraticSpectral
import MMNNTrain.InitializationActualStrictComplementCovarianceResolventFiber
import MMNNTrain.InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport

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

end

end MMNNTrain
