import MMNNTrain.FiniteFiveBoxPerturbation
import MMNNTrain.InitializationFrozenHiddenTaylorCandidateScoreFamilyComparison

/-!
Deterministic five-score box transfer from the exact initialized hidden-kick
family to its frozen hidden-Taylor candidate. The transfer is restricted to
an explicitly supplied good event and retains the literal Taylor error budget.
It is not a Gaussian-law or probability lower-bound statement.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On a good event where the scalar Taylor budget is at most `δ`, the five
exact hidden-kick scores lying in a radius-`t` box force the frozen candidate
scores into the radius-`t + δ` box. -/
theorem initializationActualHiddenKickScoreFamily_finiteFiveAbsBoxEvent_subset_candidate
    {n r : ℕ} (B A W H R V : ℝ) (good : Set (InitializationCoordinate n r → ℝ))
    {δ t : ℝ} (M : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hgood : ∀ z ∈ good, z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (herror : ∀ z ∈ good,
      initializationFullEntryHiddenTaylorScoreComparisonError W H R V z M ≤ δ)
    (hresidual : ∀ z ∈ good, ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (hactual : ∀ z ∈ good, ∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
          (initializationOutputAmplitudeVector n r z)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) (a j) y
          (initializationOutputAmplitudeVector n r z) * v j y)
      normalizedIntervalMeasure)
    (hcandidate : ∀ z ∈ good, ∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
        initializationFullEntryHiddenTaylorResponseCandidate z M (a j) y * v j y)
      normalizedIntervalMeasure) :
    good ∩ finiteFiveAbsBoxEvent (initializationActualHiddenKickScoreFamily n r 5 target v a) t ⊆
      finiteFiveAbsBoxEvent
        (initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
          (initializationCoordinateCovectorFamily a))
        (t + δ) := by
  apply finiteFiveAbsBoxEvent_subset_of_abs_sub_le
  intro z hz j
  exact (abs_initializationActualHiddenKickScoreFamily_sub_candidateScoreFamily_le
    B A W H R V hcenter hW hR (hgood z hz) M target v a (hresidual z hz) hsection
    (hactual z hz) (hcandidate z hz) j).trans (herror z hz)

/-- The preceding factorial-good-event box transfer gives the corresponding
measure upper bound for the exact five-score small box. -/
theorem measure_inter_initializationActualHiddenKickScoreFamily_finiteFiveAbsBoxEvent_le_candidate
    {n r : ℕ} (B A W H R V : ℝ) (μ : Measure (InitializationCoordinate n r → ℝ))
    (good : Set (InitializationCoordinate n r → ℝ)) {δ t : ℝ} (M : ℕ) (target : ℝ → ℝ)
    (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hgood : ∀ z ∈ good, z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (herror : ∀ z ∈ good,
      initializationFullEntryHiddenTaylorScoreComparisonError W H R V z M ≤ δ)
    (hresidual : ∀ z ∈ good, ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (hactual : ∀ z ∈ good, ∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
          (initializationOutputAmplitudeVector n r z)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) (a j) y
          (initializationOutputAmplitudeVector n r z) * v j y)
      normalizedIntervalMeasure)
    (hcandidate : ∀ z ∈ good, ∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
        initializationFullEntryHiddenTaylorResponseCandidate z M (a j) y * v j y)
      normalizedIntervalMeasure) :
    μ (good ∩
      finiteFiveAbsBoxEvent (initializationActualHiddenKickScoreFamily n r 5 target v a) t) ≤
      μ (finiteFiveAbsBoxEvent
        (initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
          (initializationCoordinateCovectorFamily a))
        (t + δ)) :=
  measure_mono (initializationActualHiddenKickScoreFamily_finiteFiveAbsBoxEvent_subset_candidate
    B A W H R V good M target v a hcenter hW hR hgood herror hresidual hsection hactual
    hcandidate)

end

end MMNNTrain
