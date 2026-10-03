import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyComparison
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScaledFactorialScoreComparison

/-!
Finite deterministic comparison of the exact hidden-kick score family with
its hidden-Taylor candidates on the rescaled factorial-Cauchy good event.
This is only a coordinatewise package of the scalar comparison, with no
probability or anti-concentration conclusion.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the rescaled factorial hidden-good event, every coordinate of a finite
exact score family has the scalar rescaled-Taylor error bound. -/
theorem abs_initializationActualHiddenKickScoreFamily_sub_scaledFactorialHiddenTaylorKickScoreFamily_le
    {n r q : ℕ} (B A W H R V : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) (target : ℝ → ℝ) (v : Fin q → ℝ → ℝ) (a : Fin q → Fin r)
    (hresidual : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ j : Fin q, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (hactual : ∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
          (initializationOutputAmplitudeVector n r z)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) (a j) y
          (initializationOutputAmplitudeVector n r z) * v j y)
      normalizedIntervalMeasure)
    (hcandidate : ∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
        initializationFullEntryHiddenTaylorResponseCandidate z M (a j) y * v j y)
      normalizedIntervalMeasure) :
    ∀ j,
      |initializationActualHiddenKickScoreFamily n r q target v a z j -
        initializationFullEntryHiddenTaylorKickScoreFamily n r M q target v a z j| ≤
        initializationScoreComparisonErrorOfTail
          (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
          (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) := by
  intro j
  simpa only [initializationActualHiddenKickScoreFamily,
    initializationFullEntryHiddenTaylorKickScoreFamily] using
    abs_initialHiddenKickScore_sub_scaledFactorialHiddenTaylorCandidate_le
      B A W H R V hL hcenter hW hR hz M target (v j) (a j) hresidual (hsection j)
        (hactual j) (hcandidate j)

/-- The rescaled factorial comparison transfers to the generic finite frozen
candidate family at the coordinate covectors selecting its hidden columns. -/
theorem abs_initializationActualHiddenKickScoreFamily_sub_scaledFactorialCandidateScoreFamily_le
    {n r q : ℕ} (B A W H R V : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) (target : ℝ → ℝ) (v : Fin q → ℝ → ℝ) (a : Fin q → Fin r)
    (hresidual : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ j : Fin q, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (hactual : ∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
          (initializationOutputAmplitudeVector n r z)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) (a j) y
          (initializationOutputAmplitudeVector n r z) * v j y)
      normalizedIntervalMeasure)
    (hcandidate : ∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
        initializationFullEntryHiddenTaylorResponseCandidate z M (a j) y * v j y)
      normalizedIntervalMeasure) :
    ∀ j,
      |initializationActualHiddenKickScoreFamily n r q target v a z j -
        initializationFrozenHiddenTaylorCandidateScoreFamily n r M q target v
          (initializationCoordinateCovectorFamily a) z j| ≤
        initializationScoreComparisonErrorOfTail
          (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
          (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) := by
  rw [← initializationFullEntryHiddenTaylorKickScoreFamily_eq_candidateScoreFamily z target v a M]
  exact abs_initializationActualHiddenKickScoreFamily_sub_scaledFactorialHiddenTaylorKickScoreFamily_le
    B A W H R V hL hcenter hW hR hz M target v a hresidual hsection hactual hcandidate

end

end MMNNTrain
