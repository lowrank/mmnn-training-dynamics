import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskZeroCutoffComplementTail
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskScoreMarginSchedule

/-!
# Polynomial strict-projection chord error

At the zero singular cutoff, the source complement has radius `n⁻¹⁰`, while
the strict-high source radius can be `n³ + n⁻¹⁰`. These scales make the
projected chord-distance error at most one once the rank, kick, entry cap,
and fixed target coefficient sum lie below elementary width bounds.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The sharp complement radius absorbs the cubic strict-high source radius
in the precise chord-distance error used by the strict-projection shell. -/
theorem zeroCutoff_projectionChordError_le_one
    (n r : ℕ) (hn : 2 ≤ n) (expansion B S : ℝ)
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (hexpansion : |expansion| ≤ (n : ℝ))
    (hB : 0 ≤ B) (hBwidth : B ≤ (n : ℝ))
    (hS : 0 ≤ S) (hSwidth : S ≤ (n : ℝ)) :
    (r : ℝ) * |expansion| *
        ((1 / (n : ℝ) ^ 10) *
          (B + S + 2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) +
            1 / (n : ℝ) ^ 10)) ≤ 1 := by
  have hN : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hN10 : 1 ≤ (n : ℝ) ^ 10 := by
    have hN1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hN1 10]
  have hcomp : 1 / (n : ℝ) ^ 10 ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 10)).mpr
    linarith
  have hNcube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hNtwo : 1 ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) :=
      mul_nonneg hN0.le (by linarith)
    nlinarith
  have hcubeOne : 1 ≤ (n : ℝ) ^ 3 := by linarith
  have hbracket :
      B + S + 2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) +
          1 / (n : ℝ) ^ 10 ≤ 7 * (n : ℝ) ^ 3 := by
    nlinarith
  have hbracket0 : 0 ≤
      B + S + 2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) +
        1 / (n : ℝ) ^ 10 := by positivity
  calc
    (r : ℝ) * |expansion| *
        ((1 / (n : ℝ) ^ 10) *
          (B + S + 2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) +
            1 / (n : ℝ) ^ 10)) ≤
        (2 * (n : ℝ)) * (n : ℝ) *
          ((1 / (n : ℝ) ^ 10) * (7 * (n : ℝ) ^ 3)) := by
      gcongr
    _ = 14 / (n : ℝ) ^ 5 := by field_simp; ring
    _ ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 5)).mpr
      have hpow : (2 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := by gcongr
      nlinarith

/-- At logarithmic rank and manuscript kick scale, the actual strict-projection
chord-distance error with the sharp source radii is eventually at most one. -/
theorem eventually_zeroCutoff_projectionChordError_le_one
    (target : RealTrigPolynomial) (R lambda B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
          ((1 / (n : ℝ) ^ 10) *
            (B + target.coefficientSum +
              2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) +
              1 / (n : ℝ) ^ 10)) ≤ 1 := by
  have hBwidth : ∀ᶠ n : ℕ in atTop, B ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)
  have hSwidth : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop target.coefficientSum)
  filter_upwards [eventually_ge_atTop 2,
      eventually_logarithmicHiddenRank_cast_le_two_mul (R := R),
      eventually_abs_log_rpow_le_width lambda, hBwidth, hSwidth] with
    n hn hrank hexpansion hBwidth hSwidth
  dsimp only
  exact zeroCutoff_projectionChordError_le_one n (logarithmicHiddenRank R n)
    hn ((Real.log (n : ℝ)) ^ lambda) B target.coefficientSum
      hrank hexpansion hB hBwidth target.coefficientSum_nonneg hSwidth

/-- The disk envelope and Schur threshold fit below the manuscript kick-score
product with one extra unit reserved for strict projection. -/
theorem eventually_initialHiddenDiskEnvelope_add_schurRoot_add_one_le_kickScore
    {R : ℝ} (hR : 0 < R) (diskD zeta D delta : ℝ)
    (hdiskD : 0 ≤ diskD) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n diskD
      let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
        (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
      C + Real.sqrt (6144 * Real.pi) + 1 ≤
        (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta) *
          logarithmicTailTolerance n zeta := by
  have hK : 0 ≤ initialHiddenDiskEnvelopeLogConstant := by
    unfold initialHiddenDiskEnvelopeLogConstant
    positivity
  have hSchur : 0 ≤ Real.sqrt (6144 * Real.pi) := Real.sqrt_nonneg _
  have hEnvelope :=
    eventually_calibratedInitialHiddenDiskEnvelope_le_log_width hR diskD hdiskD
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
        Real.sqrt (6144 * Real.pi) + 1 ≤
      (initialHiddenDiskEnvelopeLogConstant + Real.sqrt (6144 * Real.pi) + 1) *
        L ^ 2 := by
    have hfirst := mul_le_mul_of_nonneg_left hLsq hK
    have hsecond := mul_le_mul_of_nonneg_left hOneSq hSchur
    nlinarith
  exact hCbound.trans hKick

/-- A unit bound on the projection error spends exactly the unit of score
slack, since the logarithmic hidden rank is eventually at least one. -/
theorem projectedChordMargin_of_unit_error
    (r : ℕ) (C expansion u error : ℝ) (hr : 1 ≤ r)
    (hexpansion : 0 ≤ expansion) (herror : error ≤ 1)
    (hslack : C + Real.sqrt (6144 * Real.pi) + 1 ≤ expansion * u) :
    Real.sqrt (r : ℝ) * C + Real.sqrt (6144 * Real.pi * (r : ℝ)) + error ≤
      Real.sqrt (r : ℝ) * |expansion| * u := by
  have hrReal : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hSqrtRank : 1 ≤ Real.sqrt (r : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrReal
  have hRootFactor : Real.sqrt (6144 * Real.pi * (r : ℝ)) =
      Real.sqrt (r : ℝ) * Real.sqrt (6144 * Real.pi) := by
    rw [show 6144 * Real.pi * (r : ℝ) =
      (r : ℝ) * (6144 * Real.pi) by ring, Real.sqrt_mul (Nat.cast_nonneg r)]
  calc
    Real.sqrt (r : ℝ) * C + Real.sqrt (6144 * Real.pi * (r : ℝ)) + error =
        Real.sqrt (r : ℝ) * (C + Real.sqrt (6144 * Real.pi)) + error := by
      rw [hRootFactor]
      ring
    _ ≤ Real.sqrt (r : ℝ) * (C + Real.sqrt (6144 * Real.pi) + 1) := by
      nlinarith
    _ ≤ Real.sqrt (r : ℝ) * (expansion * u) :=
      mul_le_mul_of_nonneg_left hslack (Real.sqrt_nonneg _)
    _ = Real.sqrt (r : ℝ) * |expansion| * u := by
      rw [abs_of_nonneg hexpansion]
      ring

/-- On the manuscript logarithmic-rank schedule, the disk initial chord,
Schur threshold, and sharp strict-projection error all fit under the actual
kick times score. This is the additive margin required by the projected
localized-covariance shell. -/
theorem eventually_initialHiddenDisk_projectedChordMargin
    (target : RealTrigPolynomial) {R : ℝ} (hR : 0 < R)
    (B diskD zeta D delta : ℝ) (hB : 0 ≤ B)
    (hdiskD : 0 ≤ diskD) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n diskD
      let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
        (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
      let error := (r : ℝ) *
        |(Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)| *
          ((1 / (n : ℝ) ^ 10) *
            (B + target.coefficientSum +
              2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) +
              1 / (n : ℝ) ^ 10))
      Real.sqrt (r : ℝ) * C + Real.sqrt (6144 * Real.pi * (r : ℝ)) + error ≤
        Real.sqrt (r : ℝ) *
          |(Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)| *
            logarithmicTailTolerance n zeta := by
  have hError := eventually_zeroCutoff_projectionChordError_le_one
    target R (manuscriptLambdaExponent zeta D delta) B hB
  have hSlack :=
    eventually_initialHiddenDiskEnvelope_add_schurRoot_add_one_le_kickScore
      hR diskD zeta D delta hdiskD hD hdelta
  have hRank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [hError, hSlack, hRank, eventually_ge_atTop 2] with
    n hError hSlack hRank hn
  dsimp only at hError hSlack ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n diskD
  let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
    (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
    (complexDiskLatticeEnergyThreshold n r (δ / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)
  let u := logarithmicTailTolerance n zeta
  let error := (r : ℝ) * |expansion| *
    ((1 / (n : ℝ) ^ 10) *
      (B + target.coefficientSum +
        2 * ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) + 1 / (n : ℝ) ^ 10))
  have hError' : error ≤ 1 := by simpa only [error, expansion, r] using hError
  have hSlack' : C + Real.sqrt (6144 * Real.pi) + 1 ≤ expansion * u := by
    simpa only [C, r, δ, expansion, u] using hSlack
  have hExpansion0 : 0 ≤ expansion := by
    dsimp only [expansion]
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ n by omega))) _
  change Real.sqrt (r : ℝ) * C + Real.sqrt (6144 * Real.pi * (r : ℝ)) +
    error ≤ Real.sqrt (r : ℝ) * |expansion| * u
  exact projectedChordMargin_of_unit_error r C expansion u error hRank
    hExpansion0 hError' hSlack'

/-- The same projected margin with the actual shared Gaussian full-entry
threshold, which varies with width. This is the form needed by the manuscript
event ledger. -/
theorem eventually_initialHiddenDisk_projectedChordMargin_sharedGaussian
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
      Real.sqrt (r : ℝ) * C + Real.sqrt (6144 * Real.pi * (r : ℝ)) + error ≤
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
    eventually_initialHiddenDiskEnvelope_add_schurRoot_add_one_le_kickScore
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
  have hSlack' : C + Real.sqrt (6144 * Real.pi) + 1 ≤ expansion * u := by
    simpa only [C, r, δdisk, expansion, u] using hSlack
  have hExpansion0 : 0 ≤ expansion := by
    dsimp only [expansion]
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ n by omega))) _
  change Real.sqrt (r : ℝ) * C + Real.sqrt (6144 * Real.pi * (r : ℝ)) +
    error ≤ Real.sqrt (r : ℝ) * |expansion| * u
  exact projectedChordMargin_of_unit_error r C expansion u error hRankLower
    hExpansion0 hError hSlack'

end

end MMNNTrain
