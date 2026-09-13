import MMNNTrain.FiniteFiveBoxAntiConcentrationTransfer
import MMNNTrain.InitializationFrozenHiddenTaylorCandidateScoreFamilyEventSmallBall
import MMNNTrain.InitializationFrozenHiddenTaylorCandidateScoreFamilyFactorCertificate
import MMNNTrain.InitializationFrozenHiddenTaylorCandidateScoreFamilyIntegrable
import MMNNTrain.InitializationFrozenHiddenTaylorCandidateScoreFamilyUnconditionalSmallBall
import MMNNTrain.InitializationFrozenScaledFactorialHiddenTaylorCandidateScoreFamilyComparison
import MMNNTrain.InitializationFrozenScaledFactorialScoreComparisonErrorEnvelope
import MMNNTrain.InitializationFullEntryCompactifiedSectionMesh
import MMNNTrain.InitializationFullEntryScaledFactorialCauchyHiddenGoodEventFailure

/-!
Finite-dimensional anti-concentration transfer for the literal initialized
hidden-kick score on the calibrated, rescaled factorial-Cauchy hidden event.
The scaled deterministic error and its explicit failure probability enter only
through their public interfaces; this module does not construct a five-factor
certificate.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A five-coordinate small-ball bound for the frozen candidate transfers to the literal
nonlinear initialized score, paying the rescaled factorial-good-event failure probability. -/
theorem measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_candidate_bound
    {n r : ℕ} (B A W H R V : ℝ) (M : ℕ) {L : ℝ} {target : ℝ → ℝ}
    {v : Fin 5 → ℝ → ℝ} (a : Fin 5 → Fin r) (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual :
      ∀ z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L,
        ∀ y ∈ Icc (-1 : ℝ) 1,
          |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (t : ℝ) {c : ℝ≥0∞}
    (hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
            (initializationCoordinateCovectorFamily a) z i| ≤
            t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A L W H R V} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ + c := by
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  let ε := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r M A L W H R V
  have hperturb : ∀ z ∈ good, ∀ i,
      |initializationActualHiddenKickScoreFamily n r 5 target v a z i -
        initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
          (initializationCoordinateCovectorFamily a) z i| ≤ ε := by
    intro z hz i
    have hintegrable :=
      initializationFrozenHiddenTaylorCandidateScoreFamilyComparison_integrable_of_continuous
        z M target v a htarget hv
    exact
      (abs_initializationActualHiddenKickScoreFamily_sub_scaledFactorialCandidateScoreFamily_le
        B A W H R V hL hcenter hW hR hz M target v a (hresidual z hz) hsection
        hintegrable.1 hintegrable.2 i).trans
        (fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
          B A W H R V hA hW hH hR hV hL z hz.1 M)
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
          (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ + c := by
      rfl

/-- A global target envelope supplies the residual premise in the preceding rescaled five-score
transfer, with `B + T` as the residual budget. -/
theorem
    measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_candidate_bound_of_target_envelope
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {L : ℝ} {target : ℝ → ℝ}
    {v : Fin 5 → ℝ → ℝ} (a : Fin 5 → Fin r) (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (t : ℝ) {c : ℝ≥0∞}
    (hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v
            (initializationCoordinateCovectorFamily a) z i| ≤
            t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A L W H (B + T) V} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ + c := by
  apply measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_candidate_bound
    B A W H (B + T) V M a htarget hv hL hcenter hA hW hH (add_nonneg hB hT) hV
  · intro z hz y _
    exact fullEntryEvent_abs_initialResidualOffset_le_target_envelope
      B A W H z hz.1 target htargetBound y
  · exact hsection
  · exact hcandidate

/-- A uniform frozen five-factor certificate and the calibrated rescaled factorial-good-event
bound give an explicit five-score small-ball estimate for the literal nonlinear score. -/
theorem measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_factor_certificate
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (a : Fin 5 → Fin r) (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hn : n ≠ 0) (hr : r ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    {δ s t : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 20 * (r : ℝ)) (hs : 0 < s)
    (hfactor : HasFrozenCandidateFiveFactorCertificate n r M target v
      (initializationCoordinateCovectorFamily a) s) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + δ) +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A (factorialCauchyAllOrderCalibrationAmplitude r δ) W H (B + T) V))) ^ 5 := by
  let L := factorialCauchyAllOrderCalibrationAmplitude r δ
  let ε := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r M A L W H (B + T) V
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * (t + ε))) ^ 5
  have hL : 1 ≤ L := one_le_factorialCauchyAllOrderCalibrationAmplitude hr hδ hsmall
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
          (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ + c :=
      measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_candidate_bound_of_target_envelope
        B A W H T V M a htarget hv hL hcenter hB hA hW hH hT hV htargetBound hsection t
          hcandidate
    _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + δ) + c :=
      add_le_add_left
        (initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
          n r B A W H hn hr hδ hsmall hB hA hW hH) _
    _ = ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + δ) +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A (factorialCauchyAllOrderCalibrationAmplitude r δ) W H (B + T) V))) ^ 5 := by
      rfl

end

end MMNNTrain
