import MMNNTrain.Initialization.Fields.Score.InitializationPointScoreSampleMeasurability
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedNetScoreConditionalAdapter
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreRegularity

/-!
# Measurability of the literal interval-uniform point-score event

The initialized point-score energy is measurable at every fixed source point
and continuous in the source point for every initialized sample. A countable
dense subset of the physical interval therefore suffices to test its closed
lower-bound condition.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A pointwise measurable field with continuous source sections has a
measurable uniform lower-bound event on the physical interval. -/
private theorem measurableSet_forall_Icc_le_of_continuous_sections
    {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℝ → ℝ) (q : ℝ)
    (hm : ∀ x, Measurable (fun z ↦ F z x))
    (hc : ∀ z, Continuous (F z)) :
    MeasurableSet {z | ∀ x ∈ Icc (-1 : ℝ) 1, q ≤ F z x} := by
  obtain ⟨J, hJcount, hJdense⟩ :=
    TopologicalSpace.exists_countable_dense (Icc (-1 : ℝ) 1)
  have hEq : {z : Ω | ∀ x ∈ Icc (-1 : ℝ) 1, q ≤ F z x} =
      ⋂ t ∈ J, {z : Ω | q ≤ F z t.1} := by
    ext z
    constructor
    · intro hz
      simp only [mem_iInter]
      intro t _
      exact hz t.1 t.2
    · intro hz x hx
      have hclosed : IsClosed {t : Icc (-1 : ℝ) 1 | q ≤ F z t.1} :=
        isClosed_le continuous_const ((hc z).comp continuous_subtype_val)
      have hsubset : J ⊆ {t : Icc (-1 : ℝ) 1 | q ≤ F z t.1} := by
        intro t ht
        exact (mem_iInter.mp (mem_iInter.mp hz t) ht)
      have hclosure := (hclosed.closure_subset_iff).mpr hsubset
      have ht : (⟨x, hx⟩ : Icc (-1 : ℝ) 1) ∈ closure J := by
        rw [hJdense.closure_eq]
        trivial
      exact hclosure ht
  rw [hEq]
  exact MeasurableSet.biInter hJcount fun t _ ↦
    measurableSet_le measurable_const (hm t.1)

/-- The exact interval-uniform point-score event used by mixed-kernel renewal
is measurable for a trigonometric target. -/
theorem measurableSet_initializationPostKickMixedPointScoreGoodEvent
    (target : RealTrigPolynomial) (n r : ℕ) (q : ℝ) :
    MeasurableSet (initializationPostKickMixedPointScoreGoodEvent target n r q) := by
  let F : (InitializationCoordinate n r → ℝ) → ℝ → ℝ := fun z x ↦
    ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2
  have hm (x : ℝ) : Measurable (fun z ↦ F z x) := by
    dsimp only [F]
    apply Finset.measurable_sum
    intro i _
    exact (measurable_initializationHiddenKickPointScore target.eval
      target.continuous_eval.measurable x i).pow_const 2
  have hc (z : InitializationCoordinate n r → ℝ) : Continuous (F z) := by
    exact continuous_initialHiddenKickPointScoreEnergy
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
      target.continuous_eval
  simpa only [initializationPostKickMixedPointScoreGoodEvent,
    initialHiddenKickPointScoreEnergyAtLeast, F] using
    measurableSet_forall_Icc_le_of_continuous_sections F q hm hc

#print axioms measurableSet_initializationPostKickMixedPointScoreGoodEvent

/-- The exact post-kick mixed-net and point-score intersection is measurable. -/
theorem measurableSet_initializationPostKickMixedNetScoreGoodEvent
    (target : RealTrigPolynomial) (n r d L N : ℕ)
    (B A W H step epsilon expansion q : ℝ) :
    MeasurableSet (initializationPostKickMixedNetScoreGoodEvent target n r d L N
      B A W H step epsilon expansion q) := by
  unfold initializationPostKickMixedNetScoreGoodEvent
    initializationPostKickMixedAnalyticCurveNetGoodEvent
  exact ((measurableSet_fullEntryEvent n r B A W H).inter
    (measurableSet_initializationPostKickMixedAnalyticCurveNetBadEvent n r d L N
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H)
      step epsilon).compl).inter
    (measurableSet_initializationPostKickMixedPointScoreGoodEvent target n r q)

#print axioms measurableSet_initializationPostKickMixedNetScoreGoodEvent

end

end MMNNTrain
