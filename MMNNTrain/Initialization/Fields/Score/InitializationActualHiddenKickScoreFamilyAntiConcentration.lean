import MMNNTrain.Scaffold.Probability.SmallBall.FiniteFiveBoxAntiConcentrationTransfer
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyIntegrable
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyFactorCertificate
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyEventSmallBall
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyUnconditionalSmallBall
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScoreComparisonErrorEnvelope
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedSectionMesh
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure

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

/-- A global target envelope supplies the residual premise in the preceding
five-score transfer, with `B + T` as the residual budget. -/
theorem
    measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_candidate_bound_of_target_envelope
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (a : Fin 5 → Fin r) (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (t : ℝ) {c : ℝ≥0∞}
    (hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
            (initializationCoordinateCovectorFamily a) z i| ≤
            t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H (B + T) V} ≤
        c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ + c := by
  apply measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_candidate_bound
    B A W H (B + T) V M a htarget hv hcenter hA hW hH (add_nonneg hB hT) hV
  · intro z hz y _
    exact fullEntryEvent_abs_initialResidualOffset_le_target_envelope
      B A W H z hz.1 target htargetBound y
  · exact hsection
  · exact hcandidate

/-- A uniform frozen five-factor certificate and the calibrated factorial-good-event bound
give an explicit five-score small-ball estimate for the literal initialized nonlinear score. -/
theorem measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_factor_certificate
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (a : Fin 5 → Fin r) (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    {s t : ℝ} (hs : 0 < s)
    (hfactor : HasFrozenCandidateFiveFactorCertificate n r M target v
      (initializationCoordinateCovectorFamily a) s) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r M A W H (B + T) V))) ^ 5 := by
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H (B + T) V
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * (t + ε))) ^ 5
  have hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
            (initializationCoordinateCovectorFamily a) z i| ≤ t + ε} ≤ c := by
    simpa only [ε, c] using
      (initializationFrozenHiddenTaylorCandidateScoreFamily_finFive_abs_le_of_explicit_factors
        n r M htarget hv (initializationCoordinateCovectorFamily a) hs hfactor.1 hfactor.2)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ + c :=
      measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_candidate_bound_of_target_envelope
        B A W H T V M a htarget hv hcenter hB hA hW hH hT hV htargetBound hsection t hcandidate
    _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) + c :=
      add_le_add_left
        (initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
          n r B A W H hn hB hA hW hH) _
    _ = ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r M A W H (B + T) V))) ^ 5 := by
      rfl

/-- A five-factor certificate required only on a measurable exposed-environment event transfers
to the literal initialized score after charging both environment complements. -/
theorem measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_factor_certificate_on
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (a : Fin 5 → Fin r) (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {s t : ℝ} (hs : 0 < s)
    (hfactor : HasFrozenCandidateFiveFactorCertificateOn n r M target v
      (initializationCoordinateCovectorFamily a) s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment n r M)
          Eᶜ +
          (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
            (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + T) V))) ^ 5) := by
  apply measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_candidate_bound_of_target_envelope
    B A W H T V M a htarget hv hcenter hB hA hW hH hT hV htargetBound hsection t
  exact initializationFrozenHiddenTaylorCandidateScoreFamily_finFive_abs_le_of_explicit_factors_on
    n r M htarget hv (initializationCoordinateCovectorFamily a) E hE hs hfactor

end

end MMNNTrain
