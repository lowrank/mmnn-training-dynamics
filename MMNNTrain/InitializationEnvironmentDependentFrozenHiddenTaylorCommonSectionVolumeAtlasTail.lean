import MMNNTrain.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionVolumeAtlasSmallBall
import MMNNTrain.InitializationSelectedScoreEnergyAntiConcentration

/-!
The candidate-side tail interface for the replicated common-section atlas.

The volume atlas supplies a five-coordinate box estimate on a measurable
common-energy event.  This file records the deterministic detector that turns
that estimate into a full finite-row score-energy tail.  The complement of the
conditioning event remains explicit, so the theorem does not assert the
missing analytic common-energy probability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A full finite-row candidate score-energy small ball is contained in the
common-section volume-atlas box on the conditioning event.  The selected
normal coordinates may depend on the exposed environment, but the atlas box
already quantifies over every chart. -/
theorem measure_sum_sq_inter_preimage_commonEnergyEvent_le_of_envFrozenCandidate_volumeAtlasBox
    {n r M : ℕ} {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (F : (InitializationCoordinate n r → ℝ) → Fin r → ℝ)
    (hscore : ∀ z (a : Fin 5 → Fin r) i,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (outerWeightNormalCoordinateTuple r a) z i = F z (a i))
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
          n r M target v G t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∑ i, (F z i) ^ 2 ≤ t ^ 2} ∩
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G) ≤ c := by
  apply (measure_mono ?_).trans hbox
  intro z hz
  refine ⟨hz.2, ?_⟩
  intro k _ i
  let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
  have hselected := finiteFiveAbsBoxEvent_selected_rows_of_sum_sq_le F a ht hz.1
  rw [hscore z a i]
  exact hselected i

/-- Removing the common-energy conditioning event costs exactly its preimage
complement.  This is the candidate-side volume-tail interface consumed by a
later analytic common-energy estimate. -/
theorem measure_sum_sq_le_add_preimage_compl_of_envFrozenCandidate_volumeAtlasBox
    {n r M : ℕ} {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (F : (InitializationCoordinate n r → ℝ) → Fin r → ℝ)
    (hscore : ∀ z (a : Fin 5 → Fin r) i,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v (outerWeightNormalCoordinateTuple r a) z i = F z (a i))
    (G : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentFrozenCandidateCommonSectionVolumeAtlasSmallBoxEvent
          n r M target v G t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (F z i) ^ 2 ≤ t ^ 2} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G)ᶜ + c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let S : Set (InitializationCoordinate n r → ℝ) := {z | ∑ i, (F z i) ^ 2 ≤ t ^ 2}
  let E : Set (InitializationCoordinate n r → ℝ) :=
    (fun z ↦
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)) ⁻¹' G
  have hinter : μ (S ∩ E) ≤ c := by
    simpa only [μ, S, E] using
      (measure_sum_sq_inter_preimage_commonEnergyEvent_le_of_envFrozenCandidate_volumeAtlasBox
        v F hscore G ht hbox)
  calc
    μ S ≤ μ (Eᶜ ∪ (S ∩ E)) := by
      apply measure_mono
      intro z hz
      by_cases hzE : z ∈ E
      · exact Or.inr ⟨hz, hzE⟩
      · exact Or.inl hzE
    _ ≤ μ Eᶜ + μ (S ∩ E) := measure_union_le _ _
    _ ≤ μ Eᶜ + c := add_le_add_right hinter _

end

end MMNNTrain
