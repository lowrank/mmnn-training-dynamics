import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldRandomEnvironmentTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickHiddenSiteBallGrid

/-!
# Gaussian matrix-field tail on a finite site-direction grid

Conditioning on the complete non-amplitude environment permits a finite union
inside each Gaussian amplitude fiber.  The environment exception is therefore
charged only once, not once per grid point.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 600000

private theorem postKickMatrixField_frozenAmplitudeMap_absTail
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (site direction : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOutputAmplitudeVector n r)).real
      {a | t ≤ |postKickMatrixEnvironmentAmplitudeField site direction e a|} ≤
        2 * Real.exp (-t ^ 2 /
          (2 * (postKickInitializedMatrixFieldVarianceProxy
            (postKickMatrixEnvironmentOuterWeight e)
            (postKickMatrixEnvironmentOuterBias e) site direction : ℝ))) := by
  have hAmp : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hpre : MeasurableSet
      {a : Fin n → ℝ | t ≤ |postKickMatrixEnvironmentAmplitudeField site direction e a|} := by
    unfold postKickMatrixEnvironmentAmplitudeField postKickAnchoredMatrixFieldQuadratic
    apply measurableSet_le measurable_const
    fun_prop
  rw [map_measureReal_apply hAmp hpre]
  change (initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).real
      {sample | t ≤ |postKickAnchoredMatrixFieldQuadratic
        (postKickMatrixEnvironmentOuterWeight e)
        (postKickMatrixEnvironmentOuterBias e) site direction
        (initializationOutputAmplitudeVector n r sample)|} ≤ _
  exact postKickInitializedMatrixField_absTail
    (postKickMatrixEnvironmentOuterWeight e)
    (postKickMatrixEnvironmentOuterBias e) site direction ht

private theorem measure_le_of_measureReal_le
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {s : Set α} {c : ℝ} (hc : 0 ≤ c) (h : ν.real s ≤ c) :
    ν s ≤ ENNReal.ofReal c := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  simpa only [Measure.real, ENNReal.toReal_ofReal hc] using h

/-- A simultaneous fixed-site tail on arbitrary finite deterministic site and
direction families.  The scalar proxy bound is required uniformly on one
measurable non-amplitude environment event. -/
theorem postKickInitializedMatrixField_finiteGrid_absTail_measure_le
    {n r : ℕ} {ι β : Type*} [Fintype ι] [Fintype β]
    (site : ι → Fin r → ℝ) (direction : β → Fin r → ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (t q : ℝ) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hproxyTail : ∀ e ∈ E, ∀ j : ι, ∀ u : β,
      2 * Real.exp (-t ^ 2 /
        (2 * (postKickInitializedMatrixFieldVarianceProxy
          (postKickMatrixEnvironmentOuterWeight e)
          (postKickMatrixEnvironmentOuterBias e)
          (site j) (direction u) : ℝ))) ≤ q) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      {sample | ∃ j : ι, ∃ u : β,
        t ≤ |postKickAnchoredMatrixFieldQuadratic
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias
          (site j) (direction u)
          (initializationOutputAmplitudeVector n r sample)|} ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)) Eᶜ +
        ENNReal.ofReal
          ((Fintype.card ι * Fintype.card β : ℕ) * q) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := initializationOutputAmplitudeVector n r
  let κ : Kernel (NonAmplitudeEnvironment n r) (Fin n → ℝ) := Kernel.const _ (μ.map Y)
  let S : Set (NonAmplitudeEnvironment n r × (Fin n → ℝ)) :=
    ⋃ p : ι × β,
      {ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) |
        t ≤ |postKickMatrixEnvironmentAmplitudeField (site p.1)
          (direction p.2) ea.1 ea.2|}
  have hS : MeasurableSet S := by
    dsimp only [S]
    apply MeasurableSet.iUnion
    intro p
    have hfield := measurable_uncurry_postKickMatrixEnvironmentAmplitudeField (n := n)
      (site p.1) (direction p.2)
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp hfield)
  have hAmp : Measurable Y := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure (μ.map Y) :=
    Measure.isProbabilityMeasure_map hAmp.aemeasurable
  let _ : IsMarkovKernel κ := by
    dsimp only [κ]
    infer_instance
  let _ : IsSFiniteKernel κ := by infer_instance
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_outputAmplitudeVector_hasCondDistrib_nonAmplitudeEnvironmentTuple n r
  have hfiber (e : NonAmplitudeEnvironment n r) (he : e ∈ E) :
      κ e {a | (e, a) ∈ S} ≤
        ENNReal.ofReal
          ((Fintype.card ι * Fintype.card β : ℕ) * q) := by
    have hfixed (p : ι × β) :
        (μ.map Y).real
          {a | t ≤ |postKickMatrixEnvironmentAmplitudeField
            (site p.1) (direction p.2) e a|} ≤ q := by
      exact (postKickMatrixField_frozenAmplitudeMap_absTail e
        (site p.1) (direction p.2) ht).trans (hproxyTail e he p.1 p.2)
    have hSfiber : {a : Fin n → ℝ | (e, a) ∈ S} =
        ⋃ p : ι × β,
          {a | t ≤ |postKickMatrixEnvironmentAmplitudeField
            (site p.1) (direction p.2) e a|} := by
      ext a
      simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq]
    have htail : (μ.map Y).real {a | (e, a) ∈ S} ≤
        (Fintype.card ι * Fintype.card β : ℕ) * q := by
      rw [hSfiber]
      calc
        _ ≤ ∑ p : ι × β,
            (μ.map Y).real {a | t ≤ |postKickMatrixEnvironmentAmplitudeField
              (site p.1) (direction p.2) e a|} :=
          measureReal_iUnion_fintype_le _
        _ ≤ ∑ _p : ι × β, q := by
          apply Finset.sum_le_sum
          intro p _
          exact hfixed p
        _ = (Fintype.card ι * Fintype.card β : ℕ) * q := by
          simp [Fintype.card_prod]
    change (μ.map Y) {a | (e, a) ∈ S} ≤ _
    exact measure_le_of_measureReal_le (μ.map Y)
      (mul_nonneg (Nat.cast_nonneg _) hq) htail
  have hmeasure :=
    HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hcond hE hS hfiber
  change μ {sample | (X sample, Y sample) ∈ S} ≤ _ at hmeasure
  simpa only [μ, Y, X, S, Set.mem_iUnion, Set.mem_ofPred_eq, Prod.exists,
    postKickMatrixEnvironmentAmplitudeField_actual_eq] using hmeasure

/-- The explicit hidden-site ball grid is a direct finite-site instance; the
direction family may be any finite mesh, including a later fine sphere net. -/
theorem postKickInitializedMatrixField_hiddenSiteGrid_absTail_measure_le
    {n r : ℕ} {β : Type*} [Fintype β]
    (R ε : ℝ) (direction : β → Fin r → ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (t q : ℝ) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hproxyTail : ∀ e ∈ E, ∀ j : hiddenSiteBallGridIndex r R ε, ∀ u : β,
      2 * Real.exp (-t ^ 2 /
        (2 * (postKickInitializedMatrixFieldVarianceProxy
          (postKickMatrixEnvironmentOuterWeight e)
          (postKickMatrixEnvironmentOuterBias e)
          (hiddenSiteBallGridNode r R ε j) (direction u) : ℝ))) ≤ q) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      {sample | ∃ j : hiddenSiteBallGridIndex r R ε, ∃ u : β,
        t ≤ |postKickAnchoredMatrixFieldQuadratic
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias
          (hiddenSiteBallGridNode r R ε j) (direction u)
          (initializationOutputAmplitudeVector n r sample)|} ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)) Eᶜ +
        ENNReal.ofReal
          (((hiddenSiteBallGridResolution r R ε + 1) ^ r * Fintype.card β : ℕ) * q) := by
  simpa only [hiddenSiteBallGridIndex_card] using
    (postKickInitializedMatrixField_finiteGrid_absTail_measure_le
      (hiddenSiteBallGridNode r R ε) direction E hE t q ht hq hproxyTail)

#print axioms postKickInitializedMatrixField_finiteGrid_absTail_measure_le
#print axioms postKickInitializedMatrixField_hiddenSiteGrid_absTail_measure_le

end

end MMNNTrain
