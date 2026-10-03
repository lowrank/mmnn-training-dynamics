import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskEnvelopeSchedule
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskScoreExponentSlack

/-!
# Manuscript-schedule initial disk versus kick-score margin

The calibrated initial disk envelope is only logarithmic, while the
manuscript kick times inverse-log score radius has more than two spare
logarithmic powers. Their combination meets the unprojected localized
Gaussian lower-chord threshold eventually.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The calibrated initial disk envelope and the Gaussian Schur threshold
fit inside kick times score on the manuscript exponent schedule. -/
theorem eventually_initialHiddenDiskEnvelope_add_schurRoot_le_kickScore
    {R : ℝ} (hR : 0 < R) (diskD zeta D delta : ℝ)
    (hdiskD : 0 ≤ diskD) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n diskD
      let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
        (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
      C + Real.sqrt (6144 * Real.pi) ≤
        (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta) *
          logarithmicTailTolerance n zeta := by
  have hCnonneg : 0 ≤ initialHiddenDiskEnvelopeLogConstant := by
    unfold initialHiddenDiskEnvelopeLogConstant
    positivity
  have hSchur : 0 ≤ Real.sqrt (6144 * Real.pi) := Real.sqrt_nonneg _
  have hEnvelope :=
    eventually_calibratedInitialHiddenDiskEnvelope_le_log_width hR diskD hdiskD
  have hKick := eventually_const_mul_log_sq_le_manuscriptKickScore
    zeta D delta (initialHiddenDiskEnvelopeLogConstant +
      Real.sqrt (6144 * Real.pi)) hD hdelta
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hEnvelope, hKick, hlog] with n hEnvelope hKick hlog
  dsimp only at hEnvelope ⊢
  let L := Real.log (n : ℝ)
  have hLsq : L ≤ L ^ 2 := by
    have hnonneg : 0 ≤ L * (L - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hOneSq : 1 ≤ L ^ 2 := by nlinarith
  have hCbound :
      initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
          (complexDiskLatticeNodeThreshold (logarithmicHiddenRank R n) 2 n
            (logarithmicTailTolerance n diskD / 2))
          (complexDiskLatticeEnergyThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n diskD / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n
            (logarithmicHiddenRank R n) (logarithmicTailTolerance n diskD)) +
        Real.sqrt (6144 * Real.pi) ≤
      (initialHiddenDiskEnvelopeLogConstant + Real.sqrt (6144 * Real.pi)) * L ^ 2 := by
    have hfirst := mul_le_mul_of_nonneg_left hLsq hCnonneg
    have hsecond := mul_le_mul_of_nonneg_left hOneSq hSchur
    nlinarith
  exact hCbound.trans hKick

/-- The exact squared chord margin from the disk shell eventually exceeds
the localized Gaussian covariance threshold `6144 pi r`. -/
theorem eventually_canonicalLowerChordThreshold_le_calibratedDiskScoreMargin_sq
    {R : ℝ} (hR : 0 < R) (diskD zeta D delta : ℝ)
    (hdiskD : 0 ≤ diskD) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n diskD
      let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
        (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
      6144 * Real.pi * (r : ℝ) ≤
        (Real.sqrt (r : ℝ) *
          |(Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)| *
          Real.sqrt ((logarithmicTailTolerance n zeta) ^ 2) -
          Real.sqrt ((r : ℝ) * C ^ 2)) ^ 2 := by
  have hmargin :=
    eventually_initialHiddenDiskEnvelope_add_schurRoot_le_kickScore
      hR diskD zeta D delta hdiskD hD hdelta
  filter_upwards [hmargin, eventually_ge_atTop 16] with n hmargin hn
  dsimp only at hmargin ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n diskD
  let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
    (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
    (complexDiskLatticeEnergyThreshold n r (δ / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
  have hnpos : 0 < n := by omega
  have hC : 0 ≤ C :=
    initializationComplexDiskLatticeFullHiddenEnvelope_nonneg n 2 n
      (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
      (by norm_num) hnpos (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hu : 0 ≤ logarithmicTailTolerance n zeta :=
    (logarithmicTailTolerance_pos (by omega : 1 < n) zeta).le
  have hexp : 0 ≤ (Real.log (n : ℝ)) ^
      (manuscriptLambdaExponent zeta D delta) :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ n by omega))) _
  exact canonicalLowerChordThreshold_le_diskScoreMargin_sq r hC hu
    (by simpa only [C, abs_of_nonneg hexp] using hmargin)

end

end MMNNTrain
