import MMNNTrain.FiniteFiveBoxAntiConcentrationTransfer
import MMNNTrain.InitializationFrozenHiddenTaylorCandidateScoreFamilyIntegrable
import MMNNTrain.InitializationFrozenHiddenTaylorScoreComparisonErrorEnvelope

/-!
Finite-dimensional anti-concentration transfer for the literal initialized
hidden-kick score. A frozen-candidate small-ball bound transfers with the
explicit factorial-good-event failure probability and Taylor box enlargement.
The theorem deliberately leaves both quantitative inputs as hypotheses.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A five-coordinate small-ball bound for the full frozen candidate transfers
to the literal nonlinear initialized score, paying the complement of the
factorial good event and the explicit full-entry Taylor enlargement. -/
theorem measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_candidate_bound
    {n r : ℕ} (B A W H R V : ℝ) (M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (a : Fin 5 → Fin r) (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (t : ℝ) {c : ℝ≥0∞}
    (hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
            (initializationCoordinateCovectorFamily a) z i| ≤
            t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ + c := by
  let good := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V
  have hperturb : ∀ z ∈ good, ∀ i,
      |initializationActualHiddenKickScoreFamily n r 5 target v a z i -
        initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
          (initializationCoordinateCovectorFamily a) z i| ≤ ε := by
    intro z hz i
    have hintegrable :=
      initializationFrozenHiddenTaylorCandidateScoreFamilyComparison_integrable_of_continuous
        z M target v a htarget hv
    exact
      (abs_initializationActualHiddenKickScoreFamily_sub_candidateScoreFamily_le
        B A W H R V hcenter hW hR hz M target v a (hresidual z hz) hsection
        hintegrable.1 hintegrable.2 i).trans
        (fullEntryEvent_initializationFullEntryHiddenTaylorScoreComparisonError_le
          B A W H R V hA hW hH hR hV z hz.1 M)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) goodᶜ +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            {z | ∀ i,
              |initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
                (initializationCoordinateCovectorFamily a) z i| ≤ t + ε} :=
      measure_finiteFiveAbsBoxEvent_le_measure_compl_add
        (initializationProbabilitySpace n r) good
        (initializationActualHiddenKickScoreFamily n r 5 target v a)
        (initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
          (initializationCoordinateCovectorFamily a)) hperturb
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) goodᶜ +
          c :=
      add_le_add_right (by simpa only [good, ε] using hcandidate) _
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ + c := by
      rfl

end

end MMNNTrain
