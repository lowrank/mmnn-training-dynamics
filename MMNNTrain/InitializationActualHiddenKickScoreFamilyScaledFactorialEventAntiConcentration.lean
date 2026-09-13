import MMNNTrain.InitializationActualHiddenKickScoreFamilyScaledFactorialAntiConcentration
import MMNNTrain.InitializationFrozenHiddenTaylorCandidateScoreFamilyCovarianceCertificate

/-!
Localized anti-concentration transfer for the literal initialized hidden score.

The finite covariance certificate is required only on a measurable exposed
environment event.  Its complement and the rescaled all-order Taylor-tail
failure remain explicit charges; this file does not construct either input.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- An eventwise frozen five-factor certificate transfers through the rescaled
all-order hidden Taylor comparison to the literal initialized five-score field. -/
theorem
    measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_factor_certificate_on
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {L : ℝ} {target : ℝ → ℝ}
    {v : Fin 5 → ℝ → ℝ} (a : Fin 5 → Fin r) (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {s t : ℝ} (hs : 0 < s)
    (hfactor : HasFrozenCandidateFiveFactorCertificateOn n r M target v
      (initializationCoordinateCovectorFamily a) s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment n r M)
          Eᶜ +
          (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
            (2 * (t +
              initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                n r M A L W H (B + T) V))) ^ 5) := by
  apply
    measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_candidate_bound_of_target_envelope
    B A W H T V M a htarget hv hL hcenter hB hA hW hH hT hV htargetBound hsection t
  exact initializationFrozenHiddenTaylorCandidateScoreFamily_finFive_abs_le_of_explicit_factors_on
    n r M htarget hv (initializationCoordinateCovectorFamily a) E hE hs hfactor

/-- The covariance-form version of the eventwise certificate feeds directly
into the rescaled all-order transfer. -/
theorem
    measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_covariance_certificate_on
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {L : ℝ} {target : ℝ → ℝ}
    {v : Fin 5 → ℝ → ℝ} (a : Fin 5 → Fin r) (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) (hr : r ≠ 0) (hL : 1 ≤ L)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V) (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {s t : ℝ} (hs : 0 < s)
    (hcertificate : HasFrozenCandidateFiveCovarianceCertificateOn n r M target v
      (initializationCoordinateCovectorFamily a) s htarget hv E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment n r M)
          Eᶜ +
          (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
            (2 * (t +
              initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                n r M A L W H (B + T) V))) ^ 5) := by
  apply
    measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_factor_certificate_on
    B A W H T V M a htarget hv hL hcenter hB hA hW hH hT hV htargetBound hsection E hE hs
  exact HasFrozenCandidateFiveFactorCertificateOn.of_covariance
    (initializationCoordinateCovectorFamily a) hr htarget hv E hcertificate

/-- At the calibrated rescaled amplitude, the eventwise covariance transfer
has the explicit full-entry-plus-tail failure charge. -/
theorem
    measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_factor_certificate_on_calibrated
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (a : Fin 5 → Fin r) (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hn : n ≠ 0) (hr : r ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1, |v j y| ≤ V)
    {δ s t : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 20 * (r : ℝ)) (hs : 0 < s)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E)
    (hfactor : HasFrozenCandidateFiveFactorCertificateOn n r M target v
      (initializationCoordinateCovectorFamily a) s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + δ) +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment n r M)
          Eᶜ +
          (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
            (2 * (t +
              initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                n r M A (factorialCauchyAllOrderCalibrationAmplitude r δ) W H
                  (B + T) V))) ^ 5) := by
  let L := factorialCauchyAllOrderCalibrationAmplitude r δ
  have hL : 1 ≤ L := one_le_factorialCauchyAllOrderCalibrationAmplitude hr hδ hsmall
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i, |initializationActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)ᶜ +
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment n r M)
            Eᶜ +
            (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
              (2 * (t +
                initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                  n r M A L W H (B + T) V))) ^ 5) :=
      measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_scaledFactorial_factor_certificate_on
        B A W H T V M a htarget hv hL hcenter hB hA hW hH hT hV htargetBound hsection E hE hs
          hfactor
    _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + δ) +
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment n r M)
            Eᶜ +
            (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
              (2 * (t +
                initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                  n r M A L W H (B + T) V))) ^ 5) := by
      gcongr
      exact initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
        n r B A W H hn hr hδ hsmall hB hA hW hH
    _ = ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + δ) +
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment n r M)
            Eᶜ +
            (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
              (2 * (t +
                initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                  n r M A (factorialCauchyAllOrderCalibrationAmplitude r δ) W H
                    (B + T) V))) ^ 5) := by
      rfl

end

end MMNNTrain
