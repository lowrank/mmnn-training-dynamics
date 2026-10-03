import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyEventSmallBall
import MMNNTrain.Initialization.Reference.InitializationCompactifiedFiveUniformSmallBallNet

/-!
# Event-restricted frozen five-score small balls

This form retains the exposed good event in the left side. It is intended
for a finite chart union, where the good-event complement is paid once.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A chart-net union may use node bounds restricted to one shared good event;
the complement is then charged exactly once. -/
theorem measure_compactifiedChordEndpointSmallBall_le_of_inter_lipschitz_grid
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (μ : Measure Ω) {N : ℕ} (hN : 0 < N)
    (Y : Ω → CompactifiedChordEndpoint → F) (G : Set Ω)
    {u L : ℝ} (hL : 0 ≤ L) (hmesh : L * (4 / (N : ℝ)) ≤ u / 2)
    (hLip : ∀ z ∈ G, ∀ p q : CompactifiedChordEndpoint,
      ‖Y z p - Y z q‖ ≤ L * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|))
    (nodeFailure : ℝ≥0∞)
    (hnode : ∀ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
      μ (G ∩ {z | ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤ 3 * u / 2}) ≤
        nodeFailure) :
    μ {z | ∃ p : CompactifiedChordEndpoint, ‖Y z p‖ ≤ u} ≤
      μ Gᶜ + ((N + 1) ^ 2 : ℝ≥0∞) * nodeFailure := by
  let node : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} → Set Ω :=
    fun i ↦ G ∩ {z | ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤ 3 * u / 2}
  have hcover : G ∩ {z | ∃ p : CompactifiedChordEndpoint, ‖Y z p‖ ≤ u} ⊆
      ⋃ i, node i := by
    intro z hz
    have hzgrid := compactifiedChordEndpointSmallBall_subset_grid_of_lipschitz
      hN Y G hL hmesh hLip hz
    rcases mem_iUnion.mp hzgrid with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, ⟨hz.1, hi⟩⟩
  have hbound := measure_le_compl_add_sum_of_inter_subset_iUnion
    μ G {z | ∃ p : CompactifiedChordEndpoint, ‖Y z p‖ ≤ u}
      node (fun _ ↦ nodeFailure)
      hcover (fun i ↦ hnode i)
  simpa only [node, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_compactifiedChordEndpointFiniteNet hN, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one] using hbound

/-- On a common exposed environment event, the five-coordinate frozen
candidate has only the Gaussian box charge, with no event complement. -/
theorem initializationFrozenHiddenTaylorCandidateScoreFamily_finFive_inter_event_le
    (n r M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {s t : ℝ} (hs : 0 < s)
    (hfactor : HasFrozenCandidateFiveFactorCertificateOn n r M target v u s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment
            n r M z ∈ E ∧
        ∀ i, |initializationFrozenHiddenTaylorCandidateScoreFamily
          n r M 5 target v u z i| ≤ t} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment n r M
  let Y := initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v u
  let κ :=
    ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 htarget hv u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 htarget hv u)).snd
  let B : Set (Fin 5 → ℝ) := {x | ∀ i, |x i| ≤ t}
  let c : ℝ≥0∞ := (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  let _ : IsMarkovKernel κ := by
    dsimp [κ]
    infer_instance
  have hcond : HasCondDistrib Y X κ μ := by
    exact initializationFrozenHiddenTaylorCandidateScoreFamily_hasCondDistrib
      n r M 5 htarget hv u
  have hbox : MeasurableSet B := by
    rw [show B = ⋂ i, {x : Fin 5 → ℝ | |x i| ≤ t} by
      ext x
      simp only [B, mem_iInter, Set.mem_ofPred_eq]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i))
      measurable_const
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    simpa only [κ, B, c] using
      (initializationFrozenHiddenTaylorParametricScoreFamily_finFive_abs_le_of_explicit_factors
        n r M htarget hv u e hs (hfactor e he).1 (hfactor e he).2)
  have hbound := HasCondDistrib.measure_inter_preimage_le_mul hcond hE hbox hkernel
  change μ {z | X z ∈ E ∧ Y z ∈ B} ≤ c
  calc
    μ {z | X z ∈ E ∧ Y z ∈ B} ≤ c * μ.map X E := hbound
    _ ≤ c * 1 := by
      gcongr
      exact prob_le_one
    _ = c := by simp

#print axioms initializationFrozenHiddenTaylorCandidateScoreFamily_finFive_inter_event_le
#print axioms measure_compactifiedChordEndpointSmallBall_le_of_inter_lipschitz_grid

end

end MMNNTrain
