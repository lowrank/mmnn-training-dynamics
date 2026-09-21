import MMNNTrain.InitializationDirectTaylorH10CompactifiedScoreGlobalTail

/-!
Finite-grid transport for the direct-Taylor compactified-score complement
tail.

The exposed Cauchy/high/residual condition is shared by every hidden row and
every ordered source pair.  This module therefore charges its failure once,
then takes a finite union only of the conditional complement tails.  It is a
finite-grid statement: extending it to a continuum or an adaptive stopped
trajectory still requires separate deterministic regularity estimates.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The event that the direct-Taylor strict complement changes a compactified
score at at least one hidden row and one ordered pair from a prescribed finite
source grid by more than the source-scale tolerance. -/
def initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailEvent
    (n r M : ℕ) (tau : ℝ) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (sites : Finset ℝ) (D H E : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i : Fin r, ⋃ x : sites, ⋃ y : sites,
    initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent
      n r M tau target fixed x y i D H E

/-- The corresponding exposed-environment/high/complement pair event. -/
def initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailPairEvent
    (n r : ℕ) (target : ℝ → ℝ) (fixed : FixedParameters n r) (sites : Finset ℝ)
    (D H E : ℝ) :
    Set ((NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n) :=
  ⋃ i : Fin r, ⋃ x : sites, ⋃ y : sites,
    initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
      n r target fixed x y i D H E

/-- The finite-grid pair event is Borel whenever the target is continuous. -/
theorem measurableSet_initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailPairEvent
    (n r : ℕ) (target : ℝ → ℝ) (fixed : FixedParameters n r) (sites : Finset ℝ)
    (D H E : ℝ) (htarget : Continuous target) :
    MeasurableSet
      (initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailPairEvent
        n r target fixed sites D H E) := by
  unfold initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailPairEvent
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro x
  apply MeasurableSet.iUnion
  intro y
  exact measurableSet_lt measurable_const
    ((measurable_initialHiddenKickCompactifiedChordScore_physicalHighComplement
      target fixed x y i htarget).sub
      (measurable_initialHiddenKickCompactifiedChordScore_physicalHigh
        target fixed x y i htarget)).norm

/-- On one common exposed condition, the complete finite score grid has the
single condition-failure charge plus the literal finite sum of Cauchy Markov
charges. -/
theorem measure_initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailEvent_le_of_cauchyEnvironment
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound epsilon W tau : ℝ)
    (hn : n ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (htau : 0 ≤ tau)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (sites : Finset ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (D H E : ℝ)
    (htarget : Continuous target) (hE : 0 < E)
    (C : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hC : MeasurableSet C)
    (hcondition : ∀ p ∈ C,
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap p.1 p.2‖ ≤ H ∧
        ‖initialResidualOffsetL2 p.1 target htarget‖ ≤ D)
    (hCauchy : ∀ p ∈ C,
      p.1 ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
        n r N nodeBound energyBound biasBound epsilon W) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailEvent
        n r M tau target fixed sites D H E) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau) Cᶜ +
        ∑ _i : Fin r, ∑ _x : sites, ∑ _y : sites,
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              initializationDirectTaylorH10CauchyRemainderEnvelope
                n r N energyBound epsilon W M) ^ 2 / E ^ 2) := by
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationDirectTaylorH10StrictEnvironmentHigh n r M tau
  let Y := initializationDirectTaylorH10StrictComplement n r M tau
  let kappa := initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau
  let kappasource := initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
    n r M tau
  let S := initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailPairEvent
    n r target fixed sites D H E
  let c : ENNReal := ENNReal.ofReal ((1 / 3 : ℝ) *
    (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
      initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound epsilon W M) ^ 2 / E ^ 2)
  let _ : IsProbabilityMeasure mu := by
    dsimp only [mu]
    infer_instance
  let _ : IsProbabilityMeasure
      (mu.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel kappasource := by
    change IsMarkovKernel
      (initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
        n r M tau)
    rw [initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_sourceDirectTaylorH10StrictProjectedAmplitudePair n r M tau)
  let _ : IsMarkovKernel kappa := by
    dsimp only [kappa, initializationDirectTaylorH10StrictEnvironmentHighComplementKernel]
    infer_instance
  have hconditional : HasCondDistrib Y X kappa mu := by
    simpa only [mu, X, Y, kappa] using
      initialization_directTaylorH10StrictComplement_hasCondDistrib_given_environment_high
        hn M tau
  have hS : MeasurableSet S := by
    dsimp only [S]
    exact
      measurableSet_initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailPairEvent
        n r target fixed sites D H E htarget
  have hpreimage :
      (fun z : InitializationCoordinate n r → ℝ ↦ (X z, Y z)) ⁻¹' S =
        initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailEvent
          n r M tau target fixed sites D H E := by
    ext z
    simp only [X, Y, S,
      initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailEvent,
      initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailPairEvent,
      initializationDirectTaylorH10StrictComplementCompactifiedScoreTailEvent,
      initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent,
      initializationDirectTaylorH10StrictEnvironmentHigh,
      initializationDirectTaylorH10StrictComplement, Set.mem_preimage, Set.mem_iUnion,
      Set.mem_setOf_eq]
  have hsingle (p : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)
      (hp : p ∈ C) (i : Fin r) (x y : sites) :
      kappa p {u | (p, u) ∈
        initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
          n r target fixed x y i D H E} ≤ c := by
    rcases hcondition p hp with ⟨hsourceHigh, hresidual⟩
    calc
      kappa p {u | (p, u) ∈
          initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
            n r target fixed x y i D H E} ≤
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm p.1 M hM) ^ 2 /
              E ^ 2) := by
        simpa only [kappa,
          initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent,
          Set.mem_setOf_eq] using
          initialization_directTaylorH10StrictComplement_compactified_score_fiber_tail
            hn p.1 p.2 tau hM htau target fixed x y hfrequency i D H E htarget hresidual
            hsourceHigh hE
      _ ≤ c := by
        simpa only [c] using
          initializationDirectTaylorH10CauchyEnvironmentEvent_markovCharge_le
            N nodeBound energyBound biasBound epsilon W tau p.1 hN (hCauchy p hp) hM htau hE
  have hkernel : ∀ p ∈ C, kappa p {u | (p, u) ∈ S} ≤
      ∑ _i : Fin r, ∑ _x : sites, ∑ _y : sites, c := by
    intro p hp
    have hset :
        {u | (p, u) ∈ S} =
          ⋃ i : Fin r, ⋃ x : sites, ⋃ y : sites,
            {u | (p, u) ∈
              initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
                n r target fixed x y i D H E} := by
      ext u
      simp only [S,
        initializationDirectTaylorH10StrictComplementCompactifiedScoreGridTailPairEvent,
        Set.mem_setOf_eq, Set.mem_iUnion]
    rw [hset]
    calc
      kappa p (⋃ i : Fin r, ⋃ x : sites, ⋃ y : sites,
          {u | (p, u) ∈
            initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
              n r target fixed x y i D H E}) ≤
          ∑ i : Fin r, kappa p (⋃ x : sites, ⋃ y : sites,
            {u | (p, u) ∈
              initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
                n r target fixed x y i D H E}) :=
        measure_iUnion_fintype_le (kappa p) _
      _ ≤ ∑ i : Fin r, ∑ x : sites, kappa p (⋃ y : sites,
          {u | (p, u) ∈
            initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
              n r target fixed x y i D H E}) := by
        apply Finset.sum_le_sum
        intro i _
        exact measure_iUnion_fintype_le (kappa p) _
      _ ≤ ∑ i : Fin r, ∑ x : sites, ∑ y : sites, c := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro x _
        calc
          kappa p (⋃ y : sites,
              {u | (p, u) ∈
                initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
                  n r target fixed x y i D H E}) ≤
              ∑ y : sites, kappa p {u | (p, u) ∈
                initializationDirectTaylorH10StrictComplementCompactifiedScoreTailPairEvent
                  n r target fixed x y i D H E} :=
            measure_iUnion_fintype_le (kappa p) _
          _ ≤ ∑ _y : sites, c := by
            apply Finset.sum_le_sum
            intro y _
            exact hsingle p hp i x y
  have htransport :=
    HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hconditional hC hS hkernel
  rw [hpreimage] at htransport
  simpa only [mu, X, c] using htransport

end

end MMNNTrain
