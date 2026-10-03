import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldFiniteGridTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldPositiveVarianceTail

/-!
# Finite-grid Gaussian matrix-field tail at a positive variance cap

The exact frozen variance may be zero.  Enlarge it to a common positive
variance before applying the Gaussian tail, then integrate the finite grid
through one conditional amplitude law.  The environment exception is charged
only once.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

set_option maxHeartbeats 600000

private theorem postKickMatrixField_frozenAmplitudeMap_absTail_of_variance_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (site direction : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (V : ℝ≥0) (hV : 0 < V)
    (hproxy : postKickInitializedMatrixFieldVarianceProxy
      (postKickMatrixEnvironmentOuterWeight e)
      (postKickMatrixEnvironmentOuterBias e) site direction ≤ V) :
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOutputAmplitudeVector n r)).real
      {a | t ≤ |postKickMatrixEnvironmentAmplitudeField site direction e a|} ≤
        2 * Real.exp (-t ^ 2 / (2 * (V : ℝ))) := by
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
  exact postKickInitializedMatrixField_absTail_of_variance_le
    (postKickMatrixEnvironmentOuterWeight e)
    (postKickMatrixEnvironmentOuterBias e) site direction ht V hV hproxy

/-- A uniform positive variance cap gives a finite-grid Gaussian tail,
including environments where some exact frozen variances vanish. -/
theorem postKickInitializedMatrixField_finiteGrid_absTail_of_variance_le
    {n r : ℕ} {ι β : Type*} [Fintype ι] [Fintype β]
    (site : ι → Fin r → ℝ) (direction : β → Fin r → ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (t : ℝ) (ht : 0 ≤ t) (V : ℝ≥0) (hV : 0 < V)
    (hproxy : ∀ e ∈ E, ∀ j : ι, ∀ u : β,
      postKickInitializedMatrixFieldVarianceProxy
        (postKickMatrixEnvironmentOuterWeight e)
        (postKickMatrixEnvironmentOuterBias e) (site j) (direction u) ≤ V) :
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
          ((Fintype.card ι * Fintype.card β : ℕ) *
            (2 * Real.exp (-t ^ 2 / (2 * (V : ℝ))))) := by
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
          ((Fintype.card ι * Fintype.card β : ℕ) *
            (2 * Real.exp (-t ^ 2 / (2 * (V : ℝ))))) := by
    have hfixed (p : ι × β) :
        (μ.map Y).real
          {a | t ≤ |postKickMatrixEnvironmentAmplitudeField
            (site p.1) (direction p.2) e a|} ≤
              2 * Real.exp (-t ^ 2 / (2 * (V : ℝ))) :=
      postKickMatrixField_frozenAmplitudeMap_absTail_of_variance_le e
        (site p.1) (direction p.2) ht V hV (hproxy e he p.1 p.2)
    have hSfiber : {a : Fin n → ℝ | (e, a) ∈ S} =
        ⋃ p : ι × β,
          {a | t ≤ |postKickMatrixEnvironmentAmplitudeField
            (site p.1) (direction p.2) e a|} := by
      ext a
      simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq]
    have htail : (μ.map Y).real {a | (e, a) ∈ S} ≤
        (Fintype.card ι * Fintype.card β : ℕ) *
          (2 * Real.exp (-t ^ 2 / (2 * (V : ℝ)))) := by
      rw [hSfiber]
      calc
        _ ≤ ∑ p : ι × β,
            (μ.map Y).real {a | t ≤ |postKickMatrixEnvironmentAmplitudeField
              (site p.1) (direction p.2) e a|} :=
          measureReal_iUnion_fintype_le _
        _ ≤ ∑ _p : ι × β, 2 * Real.exp (-t ^ 2 / (2 * (V : ℝ))) := by
          apply Finset.sum_le_sum
          intro p _
          exact hfixed p
        _ = (Fintype.card ι * Fintype.card β : ℕ) *
            (2 * Real.exp (-t ^ 2 / (2 * (V : ℝ)))) := by
          simp [Fintype.card_prod]
    change (μ.map Y) {a | (e, a) ∈ S} ≤ _
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
    exact htail
  have hmeasure :=
    HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hcond hE hS hfiber
  change μ {sample | (X sample, Y sample) ∈ S} ≤ _ at hmeasure
  simpa only [μ, Y, X, S, Set.mem_iUnion, Set.mem_ofPred_eq, Prod.exists,
    postKickMatrixEnvironmentAmplitudeField_actual_eq] using hmeasure

#print axioms postKickInitializedMatrixField_finiteGrid_absTail_of_variance_le

end

end MMNNTrain
