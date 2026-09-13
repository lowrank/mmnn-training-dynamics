import MMNNTrain.InitializationFrozenHiddenTaylorRawScore
import MMNNTrain.InitializationFrozenHiddenTaylorParametricScoreFamily

/-!
Finite deterministic comparison of exact hidden-kick score coordinates with
their finite hidden-Taylor candidates.  This only packages the scalar
factorial-good-event estimate: it gives neither an initialization probability
bound nor a covariance or small-ball certificate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The exact initialized hidden-kick scores for a finite family of source
sections and selected hidden-output coordinates. -/
def initializationActualHiddenKickScoreFamily (n r q : ℕ) (target : ℝ → ℝ)
    (v : Fin q → ℝ → ℝ) (a : Fin q → Fin r) (z : InitializationCoordinate n r → ℝ) :
    Fin q → ℝ :=
  fun j ↦ initialHiddenKickScore (nonAmplitudeEnvironmentTuple n r z) target
    (initializationOutputAmplitudeVector n r z) (v j) (a j)

/-- The raw finite hidden-Taylor candidates for the same finite family of
sections and selected hidden-output coordinates. -/
def initializationFullEntryHiddenTaylorKickScoreFamily (n r M q : ℕ) (target : ℝ → ℝ)
    (v : Fin q → ℝ → ℝ) (a : Fin q → Fin r) (z : InitializationCoordinate n r → ℝ) :
    Fin q → ℝ :=
  fun j ↦ initializationFullEntryHiddenTaylorKickScore z target (v j) M (a j)

/-- The coordinate covectors that select a prescribed finite family of
hidden-output columns. -/
def initializationCoordinateCovectorFamily {r q : ℕ} (a : Fin q → Fin r) :
    Fin q → Fin r → ℝ :=
  fun j i ↦ if i = a j then 1 else 0

/-- The raw finite hidden-Taylor family is exactly the already conditioned
generic frozen candidate family with coordinate covectors. -/
theorem initializationFullEntryHiddenTaylorKickScoreFamily_eq_candidateScoreFamily
    {n r q : ℕ} (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ)
    (v : Fin q → ℝ → ℝ) (a : Fin q → Fin r) (M : ℕ) :
    initializationFullEntryHiddenTaylorKickScoreFamily n r M q target v a z =
      initializationFrozenHiddenTaylorCandidateScoreFamily n r M q target v
        (initializationCoordinateCovectorFamily a) z := by
  funext j
  exact initializationFullEntryHiddenTaylorKickScore_eq_frozenHiddenTaylorScore z target (v j)
    M (a j)

/-- The scalar deterministic comparison budget, separated out so the finite
family statement can retain the exact scalar constants without repeating them
per coordinate. -/
def initializationFullEntryHiddenTaylorScoreComparisonError {n r : ℕ}
    (W H R V : ℝ) (z : InitializationCoordinate n r → ℝ) (M : ℕ) : ℝ :=
  V *
    ((∑ k, |(decodeInitialization z).2.outputAmplitude k|) *
        initializationFullEntryHiddenTaylorPhaseTail n r W H M *
      ((∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W +
        (∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W *
          initializationFullEntryHiddenTaylorPhaseTail n r W H M) +
      (R + ∑ k, |(decodeInitialization z).2.outputAmplitude k|) *
        ((∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W *
          initializationFullEntryHiddenTaylorPhaseTail n r W H M))

/-- On the factorial hidden-good event, every coordinate of a finite exact
score family has the scalar deterministic Taylor error bound.  The residual,
section, and integrability hypotheses remain coordinatewise. -/
theorem abs_initializationActualHiddenKickScoreFamily_sub_hiddenTaylorKickScoreFamily_le
    {n r q : ℕ} (B A W H R V : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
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
        initializationFullEntryHiddenTaylorScoreComparisonError W H R V z M := by
  intro j
  simpa only [initializationActualHiddenKickScoreFamily,
    initializationFullEntryHiddenTaylorKickScoreFamily,
    initializationFullEntryHiddenTaylorScoreComparisonError] using
    abs_initialHiddenKickScore_sub_hiddenTaylorCandidate_le B A W H R V hcenter hW hR hz M
      target (v j) (a j) hresidual (hsection j) (hactual j) (hcandidate j)

/-- The preceding deterministic error bound transfers to the generic finite
frozen candidate family at the coordinate covectors.  Continuous source
sections can therefore reuse this comparison alongside its conditional-law
interface, but no probability conclusion is made here. -/
theorem abs_initializationActualHiddenKickScoreFamily_sub_candidateScoreFamily_le
    {n r q : ℕ} (B A W H R V : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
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
        initializationFullEntryHiddenTaylorScoreComparisonError W H R V z M := by
  rw [← initializationFullEntryHiddenTaylorKickScoreFamily_eq_candidateScoreFamily z target v a M]
  exact abs_initializationActualHiddenKickScoreFamily_sub_hiddenTaylorKickScoreFamily_le
    B A W H R V hcenter hW hR hz M target v a hresidual hsection hactual hcandidate

end

end MMNNTrain
