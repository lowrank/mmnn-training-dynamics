import MMNNTrain.InitializationInitialHiddenDiskProjectionErrorScale
import MMNNTrain.InitializationPostKickPopulationGaussianLocalizedSchurRate

/-!
# Logarithmically growing chord floor for shrinking covariance

The manuscript kick-score exponent has enough room for the disk envelope,
the strict-projection error, and an additional quadratic-log Schur root.
This prepares a covariance radius of order `(log n)⁻²` rather than a fixed
`1/64` radius.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The manuscript kick-score product absorbs the disk envelope and the
quadratic-log Schur root on one common schedule. -/
theorem eventually_initialHiddenDiskEnvelope_add_scaledSchurRoot_add_one_le_kickScore
    {R : ℝ} (hR : 0 < R) (diskD zeta D delta : ℝ)
    (hdiskD : 0 ≤ diskD) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n diskD
      let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
        (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
      C + Real.sqrt (6144 * Real.pi) * (Real.log (n : ℝ)) ^ 2 + 1 ≤
        (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta) *
          logarithmicTailTolerance n zeta := by
  have hK : 0 ≤ initialHiddenDiskEnvelopeLogConstant := by
    unfold initialHiddenDiskEnvelopeLogConstant
    positivity
  have hSchur : 0 ≤ Real.sqrt (6144 * Real.pi) := Real.sqrt_nonneg _
  have hEnvelope := eventually_calibratedInitialHiddenDiskEnvelope_le_log_width
    hR diskD hdiskD
  have hKick := eventually_const_mul_log_sq_le_manuscriptKickScore
    zeta D delta
      (initialHiddenDiskEnvelopeLogConstant + Real.sqrt (6144 * Real.pi) + 1)
      hD hdelta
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
        Real.sqrt (6144 * Real.pi) * L ^ 2 + 1 ≤
      (initialHiddenDiskEnvelopeLogConstant + Real.sqrt (6144 * Real.pi) + 1) *
        L ^ 2 := by
    have hfirst := mul_le_mul_of_nonneg_left hLsq hK
    nlinarith
  exact hCbound.trans hKick

/-- A unit strict-projection error leaves a quadratic-log Schur root inside
the disk-controlled kick-score margin. -/
theorem projectedChordMargin_of_unit_error_scaled
    (r : ℕ) (C expansion u error L : ℝ) (hr : 1 ≤ r)
    (hexpansion : 0 ≤ expansion) (herror : error ≤ 1)
    (hslack : C + Real.sqrt (6144 * Real.pi) * L ^ 2 + 1 ≤ expansion * u) :
    Real.sqrt (r : ℝ) * C +
        Real.sqrt (6144 * Real.pi * (r : ℝ)) * L ^ 2 + error ≤
      Real.sqrt (r : ℝ) * |expansion| * u := by
  have hrReal : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hSqrtRank : 1 ≤ Real.sqrt (r : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrReal
  have hRootFactor : Real.sqrt (6144 * Real.pi * (r : ℝ)) =
      Real.sqrt (r : ℝ) * Real.sqrt (6144 * Real.pi) := by
    rw [show 6144 * Real.pi * (r : ℝ) =
      (r : ℝ) * (6144 * Real.pi) by ring, Real.sqrt_mul (Nat.cast_nonneg r)]
  calc
    Real.sqrt (r : ℝ) * C +
        Real.sqrt (6144 * Real.pi * (r : ℝ)) * L ^ 2 + error =
        Real.sqrt (r : ℝ) * (C + Real.sqrt (6144 * Real.pi) * L ^ 2) + error := by
      rw [hRootFactor]
      ring
    _ ≤ Real.sqrt (r : ℝ) * (C + Real.sqrt (6144 * Real.pi) * L ^ 2 + 1) := by
      nlinarith
    _ ≤ Real.sqrt (r : ℝ) * (expansion * u) :=
      mul_le_mul_of_nonneg_left hslack (Real.sqrt_nonneg _)
    _ = Real.sqrt (r : ℝ) * |expansion| * u := by
      rw [abs_of_nonneg hexpansion]
      ring

/-- The actual shared Gaussian entry cap and sharp strict-complement radius
leave a quadratic-log Schur root in the projected chord margin. -/
theorem eventually_initialHiddenDisk_projectedChordMargin_scaled_sharedGaussian
    (target : RealTrigPolynomial) {R : ℝ} (hR : 0 < R)
    (Dtail diskD zeta D delta : ℝ) (hDtail : 0 ≤ Dtail)
    (hdiskD : 0 ≤ diskD) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δtail := logarithmicTailTolerance n Dtail
      let δdisk := logarithmicTailTolerance n diskD
      let B := fullEntryGaussianTrainableThreshold n r δtail
      let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
        (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
        (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk)
      let error := (r : ℝ) *
        |(Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)| *
          ((1 / (n : ℝ) ^ 10) *
            (B + target.coefficientSum +
              2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) +
              1 / (n : ℝ) ^ 10))
      Real.sqrt (r : ℝ) * C +
          Real.sqrt (6144 * Real.pi * (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 +
          error ≤
        Real.sqrt (r : ℝ) *
          |(Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)| *
          logarithmicTailTolerance n zeta := by
  have hQuant := eventually_sharedGaussianQuantiles_le_width (R := R) hDtail
  have hRankUpper := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hExpansionUpper :=
    eventually_abs_log_rpow_le_width (manuscriptLambdaExponent zeta D delta)
  have hTarget : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop target.coefficientSum)
  have hSlack :=
    eventually_initialHiddenDiskEnvelope_add_scaledSchurRoot_add_one_le_kickScore
      hR diskD zeta D delta hdiskD hD hdelta
  have hRankLower : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 2, hQuant, hRankUpper,
      hExpansionUpper, hTarget, hSlack, hRankLower] with
    n hn hQuant hRankUpper hExpansionUpper hTarget hSlack hRankLower
  dsimp only at hQuant hSlack ⊢
  let r := logarithmicHiddenRank R n
  let δtail := logarithmicTailTolerance n Dtail
  let δdisk := logarithmicTailTolerance n diskD
  let B := fullEntryGaussianTrainableThreshold n r δtail
  let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
    (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
    (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk)
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)
  let u := logarithmicTailTolerance n zeta
  let error := (r : ℝ) * |expansion| *
    ((1 / (n : ℝ) ^ 10) *
      (B + target.coefficientSum +
        2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) + 1 / (n : ℝ) ^ 10))
  have hB0 : 0 ≤ B := by
    dsimp only [B, fullEntryGaussianTrainableThreshold]
    positivity
  have hError : error ≤ 1 := by
    apply zeroCutoff_projectionChordError_le_one n r hn expansion B
      target.coefficientSum hRankUpper hExpansionUpper hB0 hQuant.1
        target.coefficientSum_nonneg hTarget
  have hSlack' : C + Real.sqrt (6144 * Real.pi) * (Real.log (n : ℝ)) ^ 2 + 1 ≤
      expansion * u := by
    simpa only [C, r, δdisk, expansion, u] using hSlack
  have hExpansion0 : 0 ≤ expansion := by
    dsimp only [expansion]
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ n by omega))) _
  change Real.sqrt (r : ℝ) * C +
    Real.sqrt (6144 * Real.pi * (r : ℝ)) * (Real.log (n : ℝ)) ^ 2 +
      error ≤ Real.sqrt (r : ℝ) * |expansion| * u
  exact projectedChordMargin_of_unit_error_scaled r C expansion u error
    (Real.log (n : ℝ)) hRankLower hExpansion0 hError hSlack'

/-- The additive margin supplies the exact square-root lower-chord premise
for any nonnegative Schur root, including the logarithmically scaled one. -/
theorem scaledSchurRoot_disk_projection_margin
    (r : ℕ) {C expansion u error K : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (herror : 0 ≤ error) (hK : 0 ≤ K)
    (hdominance : Real.sqrt (r : ℝ) * C + K + error ≤
      Real.sqrt (r : ℝ) * |expansion| * u) :
    Real.sqrt (K ^ 2) + error ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * C ^ 2)) ^ 2) := by
  have hscore : Real.sqrt (u ^ 2) = u := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
  have hinitial : Real.sqrt ((r : ℝ) * C ^ 2) = Real.sqrt (r : ℝ) * C := by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  rw [hscore, hinitial, Real.sqrt_sq_eq_abs, abs_of_nonneg hK]
  have hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * u -
      Real.sqrt (r : ℝ) * C := by linarith
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hmargin]
  linarith

/-- The shared Gaussian schedule meets both literal projected lower-chord
premises with the squared quadratic-log Schur root as its threshold. -/
theorem eventually_initialHiddenDisk_scaledProjectedChordMarginPremises_sharedGaussian
    (target : RealTrigPolynomial) {R : ℝ} (hR : 0 < R)
    (Dtail diskD zeta D delta : ℝ) (hDtail : 0 ≤ Dtail)
    (hdiskD : 0 ≤ diskD) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δtail := logarithmicTailTolerance n Dtail
      let δdisk := logarithmicTailTolerance n diskD
      let B := fullEntryGaussianTrainableThreshold n r δtail
      let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
        (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
        (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk)
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)
      let u := logarithmicTailTolerance n zeta
      let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
      let complementRadius := 1 / (n : ℝ) ^ 10
      let K := Real.sqrt (6144 * Real.pi * (r : ℝ)) * (Real.log (n : ℝ)) ^ 2
      0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * C ^ 2) ∧
      Real.sqrt (K ^ 2) +
        (r : ℝ) * |expansion| *
          (complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
        Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
          Real.sqrt ((r : ℝ) * C ^ 2)) ^ 2) := by
  have hmargin := eventually_initialHiddenDisk_projectedChordMargin_scaled_sharedGaussian
    target hR Dtail diskD zeta D delta hDtail hdiskD hD hdelta
  filter_upwards [hmargin, eventually_ge_atTop 2] with n hmargin hn
  dsimp only at hmargin ⊢
  let r := logarithmicHiddenRank R n
  let δtail := logarithmicTailTolerance n Dtail
  let δdisk := logarithmicTailTolerance n diskD
  let B := fullEntryGaussianTrainableThreshold n r δtail
  let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
    (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
    (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk)
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)
  let u := logarithmicTailTolerance n zeta
  let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
  let complementRadius := 1 / (n : ℝ) ^ 10
  let K := Real.sqrt (6144 * Real.pi * (r : ℝ)) * (Real.log (n : ℝ)) ^ 2
  let error := (r : ℝ) * |expansion| *
    (complementRadius *
      (B + target.coefficientSum + 2 * highRadius + complementRadius))
  have hnpos : 0 < n := by omega
  have hC : 0 ≤ C :=
    initializationComplexDiskLatticeFullHiddenEnvelope_nonneg n 2 n
      (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
      (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk)
      (by norm_num) hnpos (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hu : 0 ≤ u :=
    (logarithmicTailTolerance_pos (by omega : 1 < n) zeta).le
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have herror : 0 ≤ error := by
    dsimp [error, highRadius, complementRadius]
    have hbracket : 0 ≤ B + target.coefficientSum +
        2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) + 1 / (n : ℝ) ^ 10 := by
      have hcoeff := target.coefficientSum_nonneg
      positivity
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hscore : Real.sqrt (u ^ 2) = u := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
  have hinitial : Real.sqrt ((r : ℝ) * C ^ 2) = Real.sqrt (r : ℝ) * C := by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  have hdominance : Real.sqrt (r : ℝ) * C + K + error ≤
      Real.sqrt (r : ℝ) * |expansion| * u := by
    simpa only [K, error, expansion, u, r, B, C, highRadius,
      complementRadius] using hmargin
  constructor
  · rw [hscore, hinitial]
    linarith
  · exact scaledSchurRoot_disk_projection_margin r hC hu herror hK hdominance

/-- The squared quadratic-log Schur root is exactly the lower-chord scale
required for covariance radius `(log n)⁻²/64`. -/
theorem scaledSchurLower_mul_inverseLogSq_sq
    (r : ℕ) {L : ℝ} (hL : 0 < L) :
    (Real.sqrt (6144 * Real.pi * (r : ℝ)) * L ^ 2) ^ 2 *
      (1 / L ^ 2) ^ 2 = 6144 * Real.pi * (r : ℝ) := by
  have hbase : 0 ≤ 6144 * Real.pi * (r : ℝ) := by positivity
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero _ hL.ne'
  calc
    (Real.sqrt (6144 * Real.pi * (r : ℝ)) * L ^ 2) ^ 2 *
        (1 / L ^ 2) ^ 2 =
      (Real.sqrt (6144 * Real.pi * (r : ℝ))) ^ 2 *
        ((L ^ 2) ^ 2 * (1 / L ^ 2) ^ 2) := by ring
    _ = 6144 * Real.pi * (r : ℝ) := by
      rw [Real.sq_sqrt hbase]
      field_simp

#print axioms eventually_initialHiddenDisk_projectedChordMargin_scaled_sharedGaussian
#print axioms eventually_initialHiddenDisk_scaledProjectedChordMarginPremises_sharedGaussian
#print axioms scaledSchurLower_mul_inverseLogSq_sq

end

end MMNNTrain
