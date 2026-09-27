import MMNNTrain.InitializationKernelAdaptedChordSharedLogarithmicTail
import MMNNTrain.InitializationKernelAdaptedChordExactEnergySchedule
import MMNNTrain.InitializationKernelAdaptedChordExactEnergyGlobalTail
import MMNNTrain.InitializationKernelAdaptedChordActualScoreTail
import MMNNTrain.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall
import MMNNTrain.InitializationCompactifiedActualScoreSharedEnergyBand
import MMNNTrain.InitializationFullEntryCompactifiedExactScoreFiniteNetTail
import MMNNTrain.InitializationKernelAdaptedChordCubicCalibration
import MMNNTrain.InitializationStrictLocalizedCovarianceFineShrinkingShell

/-!
# TeX target: `lem: readable shell renewal`

This paper-facing owner synchronizes the reference-field tail, its common
environment schedule, and the quarter-power exact-energy budget. The literal
uniform point-score lower tail is a later, still-open step.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal Real

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The radius in the canonical weighted small-ball theorem has squared
size `O(log log n)`.  That factor is absorbed by the strict slack in the
manuscript's cubic exponent when `δ_exp = 9/10`. -/
private theorem eventually_shellRenewal_sharpCubicScalar
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      C * (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 5)) + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)) ^ 2 *
        (6 * logarithmicTailTolerance n (D / 3 + 9 / 20)) ^ 3 ≤
          logarithmicTailTolerance n D := by
  let K : ℝ := D / 3 + 9 / 20
  let A : ℝ := 2 + target.coefficientSum
  let C₀ : ℝ := C * (216 * (2 * A ^ 2 + 4 * (D + 3) + 4 / 3))
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A]; linarith [target.coefficientSum_nonneg]
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    exact mul_nonneg hC (by positivity)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    C₀ (D + 1 / 10) hC₀
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D + 5) (by linarith)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogpow : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
    have hsmall :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp_tendsto hlog
    filter_upwards [hsmall.eventuallyLE,
      hlog.eventually (eventually_ge_atTop (2 : ℝ))] with n hsmall hlarge
    have hell : 0 < Real.log (n : ℝ) := by linarith
    have hll : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
    have hbound : Real.log (Real.log (n : ℝ)) ≤
        (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos hll,
        abs_of_pos (Real.rpow_pos_of_pos hell _)] using hsmall
    have hpow : (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤
        (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact hbound.trans hpow
  filter_upwards [hscale, hB, hloglogpow,
      hlog.eventually (eventually_gt_atTop 1), eventually_gt_atTop (1 : ℕ)]
    with n hscale hB hloglog hlog hn
  let ell := Real.log (n : ℝ)
  let B := fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
    (logarithmicTailTolerance n (D + 5))
  let R := frozenResidualNormLogarithmicRadius n (D + 3)
  let q := logarithmicTailTolerance n K
  have hell : 1 ≤ ell := by dsimp [ell]; linarith
  have hRnonneg : 0 ≤ R := frozenResidualNormLogarithmicRadius_nonneg n (D + 3)
  have hRsq := frozenResidualNormLogarithmicRadius_sq (by linarith : 0 ≤ D + 3) hlog
  have hBtwo : B ≤ 2 := by simpa only [B] using hB
  have hbase : B + target.coefficientSum ≤ A := by
    dsimp [A, B]
    linarith [target.coefficientSum_nonneg]
  have hRbound : R ^ 2 = 2 * ((D + 3) * Real.log (Real.log (n : ℝ)) + 1 / 3) := by
    simpa only [R] using hRsq
  have hRadiusSq : (B + target.coefficientSum + R) ^ 2 ≤
      (2 * A ^ 2 + 4 * (D + 3) + 4 / 3) * ell ^ (1 / 4 : ℝ) := by
    have hsumSq : (B + target.coefficientSum + R) ^ 2 ≤
        2 * A ^ 2 + 2 * R ^ 2 := by
      have hnonneg : 0 ≤ B + target.coefficientSum := by
        exact add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg
      have hle : B + target.coefficientSum ≤ A := by simpa only [A] using hbase
      nlinarith [sq_nonneg (A - R)]
    rw [hRbound] at hsumSq
    have hllbound := hloglog
    have hfactor : 1 ≤ ell ^ (1 / 4 : ℝ) := Real.one_le_rpow hell (by norm_num)
    have hterm : Real.log (Real.log (n : ℝ)) ≤ ell ^ (1 / 4 : ℝ) := by linarith
    dsimp only [ell]
    have hmul := mul_le_mul_of_nonneg_left hterm
      (by linarith : 0 ≤ 4 * (D + 3))
    nlinarith [hfactor, hmul]
  have hnReal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hellpos : 0 < ell := by dsimp only [ell]; exact Real.log_pos hnReal
  have hqexp : q ^ 3 * ell ^ (1 / 4 : ℝ) =
      logarithmicTailTolerance n (D + 11 / 10) := by
    dsimp only [q, K, ell, logarithmicTailTolerance]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hellpos.le,
      ← Real.rpow_add hellpos]
    congr 1
    ring
  have hcoef : C₀ * q ^ 3 * ell ^ (1 / 4 : ℝ) ≤
      logarithmicTailTolerance n (D + 1 / 10) := by
    have hscale' : C₀ * logarithmicTailTolerance n (D + 11 / 10) <
        logarithmicTailTolerance n (D + 1 / 10) := by
      simpa only [show D + 1 / 10 + 1 = D + 11 / 10 by ring] using hscale
    calc
      C₀ * q ^ 3 * ell ^ (1 / 4 : ℝ) = C₀ * (q ^ 3 * ell ^ (1 / 4 : ℝ)) := by ring
      _ = C₀ * logarithmicTailTolerance n (D + 11 / 10) := by rw [hqexp]
      _ ≤ logarithmicTailTolerance n (D + 1 / 10) := hscale'.le
  have hqmono : logarithmicTailTolerance n (D + 1 / 10) ≤
      logarithmicTailTolerance n D := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ ell) (by linarith)
  calc
    C * (B + target.coefficientSum + R) ^ 2 * (6 * q) ^ 3 ≤
        C₀ * q ^ 3 * ell ^ (1 / 4 : ℝ) := by
      dsimp only [C₀]
      have hprod : 0 ≤ C := hC
      have hqnonneg : 0 ≤ q := (logarithmicTailTolerance_pos hn K).le
      have hsq := hRadiusSq
      have hterm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C * (6 * q) ^ 3)
      nlinarith [sq_nonneg q]
    _ ≤ logarithmicTailTolerance n (D + 1 / 10) := hcoef
    _ ≤ logarithmicTailTolerance n D := hqmono

/-- At the manuscript kick scale `4(log n)^(-D/3-9/20)`, the existing
continuum field theorem gives one global compactified-endpoint small-ball
event.  The only loss beyond its inverse-log baseline is the explicit cubic
term, discharged using the `O(log log n)` radius rather than a coarse `O(log n)`
envelope. -/
theorem eventually_shellRenewal_manuscriptScaleReferenceFieldTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        let u := 4 * logarithmicTailTolerance n (D / 3 + 9 / 20)
        0 < u ∧
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            {z | ∃ p : CompactifiedChordEndpoint,
              ‖frozenReferenceCosineCompactifiedField n r M
                (nonAmplitudeEnvironmentTuple n r z) target
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
            2 * ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨sigma, hsigma, htail⟩ :=
    exists_eventually_frozenReferenceCosineCompactifiedField_continuumSmallBall_tail
      hR (show 0 ≤ D + 2 by linarith) target
  let C : ℝ := 256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hscalar := eventually_shellRenewal_sharpCubicScalar (R := R) hD target C hC
  have hqSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D / 3 + 9 / 20 by positivity) (by norm_num : (0 : ℝ) < 1 / 12)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htail, hscalar, hqSmall, hlog.eventually (eventually_gt_atTop 1),
      eventually_gt_atTop 1] with n htail hscalar hqSmall hlog hn
  obtain ⟨M, hM⟩ := htail
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let radius := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let q := logarithmicTailTolerance n (D / 3 + 9 / 20)
  let u := 4 * q
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hDsmall : 0 ≤ D + 3 := by linarith
  have hRad : 0 ≤ radius := by
    dsimp only [radius, B]
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hsmall : 3 * u / 2 ≤ radius := by
    have hres := frozenResidualNormLogarithmicRadius_ge_half hDsmall hlog
    have hq : q < 1 / 12 := by simpa only [q] using hqSmall
    dsimp only [u, radius]
    linarith [target.coefficientSum_nonneg]
  have hqu : 0 < q := logarithmicTailTolerance_pos hn (D / 3 + 9 / 20)
  have hfieldRaw := hM u (by dsimp [u]; positivity)
    (by simpa only [B, radius, show D + 2 + 3 = D + 5 by ring,
      show D + 2 + 1 = D + 3 by ring] using hsmall)
  have hfield :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n r M
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
        ENNReal.ofReal (logarithmicTailTolerance n (D + 2)) +
          ENNReal.ofReal (C * radius ^ 2 * (3 * u / 2) ^ 3) := by
    simpa only [C, radius, B, r, show D + 2 + 3 = D + 5 by ring,
      show D + 2 + 1 = D + 3 by ring] using hfieldRaw
  have h6q : 6 * q = 3 * u / 2 := by dsimp [u]; ring
  have hcubic : C * radius ^ 2 * (3 * u / 2) ^ 3 ≤
      logarithmicTailTolerance n D := by
    rw [← h6q]
    simpa only [C, radius, B, q, u] using hscalar
  have hqBase : logarithmicTailTolerance n (D + 2) ≤
      logarithmicTailTolerance n D := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ Real.log (n : ℝ)) (by linarith)
  have hqNonneg : 0 ≤ logarithmicTailTolerance n D :=
    (logarithmicTailTolerance_pos hn D).le
  have hfield' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n r M
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
        2 * ENNReal.ofReal (logarithmicTailTolerance n D) := by
    calc
      _ ≤ ENNReal.ofReal (logarithmicTailTolerance n (D + 2)) +
          ENNReal.ofReal (C * radius ^ 2 * (3 * u / 2) ^ 3) := hfield
      _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) +
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
        gcongr
      _ = 2 * ENNReal.ofReal (logarithmicTailTolerance n D) := by ring
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨by positivity, ?_⟩
  simpa only [r, B, radius, u, q] using hfield'

/-- One event schedule carries the cubic-scale reference-field charge and
the exact-energy compatibility data needed by the shell-renewal proof. -/
theorem eventually_shellRenewal_cubicExactEnergySchedule
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < N ∧ 0 < delta ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          M = r / 4 ∧
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 5))
          let L := B + target.coefficientSum +
            frozenResidualNormLogarithmicRadius n (D + 3)
          let rho := (n : ℝ) ^ (-(1 : ℝ) / 4)
          let q := logarithmicTailTolerance n ((D + 1) / 3)
          let u := q / (8 * (1 + L))
          scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B <
              ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) ∧
            (initializationProbabilitySpace n r :
                Measure (InitializationCoordinate n r → ℝ))
              {z | ∃ p : CompactifiedChordEndpoint,
                ‖frozenReferenceCosineCompactifiedField n r M
                  (nonAmplitudeEnvironmentTuple n r z) target
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} <
              ENNReal.ofReal (logarithmicTailTolerance n D) ∧
            0 < rho ∧
            0 < u ∧
            3 * (u ^ 2 / 6 + rho * L ^ 2) ≤ u ^ 2 ∧
            ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / rho ^ 2) <
              ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨N, delta, hN, hdelta, hfield⟩ :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicScale
      hR hD target
  have henergy :=
    eventually_quarterPower_exactEnergy_compatibility_separateThresholdCharge
      (R := R) (D₁ := D + 5) (D₂ := D + 3)
      (Dthreshold := (D + 1) / 3) (Dcharge := D) target (by linarith) (by linarith)
  refine ⟨N, delta, hN, hdelta, ?_⟩
  filter_upwards [hfield, henergy] with n hfield henergy
  obtain ⟨M, hquarter, hwidth, hgood, hsmall⟩ := hfield
  obtain ⟨hrho, hu, hcompat, hcharge⟩ := henergy
  refine ⟨M, ?_⟩
  dsimp only
  exact ⟨hquarter, hwidth, hgood, hsmall, hrho, hu, hcompat, hcharge⟩

/-- The shared cubic field schedule gives the paper's lower-tail input for
the exact compactified coefficient energy, with an explicit five-charge
inverse-log bound. -/
theorem eventually_shellRenewal_compactifiedCoefficientEnergyTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < N ∧ 0 < delta ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          M = r / 4 ∧
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 5))
          let L := B + target.coefficientSum +
            frozenResidualNormLogarithmicRadius n (D + 3)
          let q := ENNReal.ofReal (logarithmicTailTolerance n D)
          let u := logarithmicTailTolerance n ((D + 1) / 3) / (8 * (1 + L))
          (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
            {z | ∃ p : CompactifiedChordEndpoint,
              compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u ^ 2 / 6} ≤
            5 * q := by
  obtain ⟨N, delta, hN, hdelta, hdata⟩ :=
    eventually_shellRenewal_cubicExactEnergySchedule hR hD target
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := hlogAtTop.eventually (eventually_gt_atTop 1)
  refine ⟨N, delta, hN, hdelta, ?_⟩
  filter_upwards [hdata, hlog, eventually_gt_atTop (1 : ℕ)]
    with n hdata hlog hn
  obtain ⟨M, hquarter, hwidth, hgood, hfield, hrho, hu, hcompat, hcov⟩ := hdata
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let rho := (n : ℝ) ^ (-(1 : ℝ) / 4)
  let q := ENNReal.ofReal (logarithmicTailTolerance n D)
  let Lbig := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n ((D + 1) / 3) / (8 * (1 + Lbig))
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D
  let g := scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by linarith
  have hresSq : frozenResidualNormLogarithmicRadius n D ^ 2 ≤
      frozenResidualNormLogarithmicRadius n (D + 3) ^ 2 := by
    rw [frozenResidualNormLogarithmicRadius_sq hD hlog,
      frozenResidualNormLogarithmicRadius_sq (by linarith) hlog]
    have hll : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog.le
    nlinarith
  have hres : frozenResidualNormLogarithmicRadius n D ≤
      frozenResidualNormLogarithmicRadius n (D + 3) := by
    have hleft := frozenResidualNormLogarithmicRadius_nonneg n D
    have hright := frozenResidualNormLogarithmicRadius_nonneg n (D + 3)
    nlinarith
  have hLsmall : 0 ≤ L := by
    dsimp only [L]
    have hcoeff := target.coefficientSum_nonneg
    have hres' := frozenResidualNormLogarithmicRadius_nonneg n D
    linarith
  have hLschedule : 0 ≤ Lbig := by
    dsimp only [Lbig]
    have hcoeff := target.coefficientSum_nonneg
    have hres' := frozenResidualNormLogarithmicRadius_nonneg n (D + 3)
    linarith
  have hLorder : L ≤ Lbig := by
    dsimp only [L, Lbig]
    linarith
  have hLsq : L ^ 2 ≤ Lbig ^ 2 := by
    exact (sq_le_sq₀ hLsmall hLschedule).2 hLorder
  have hcompatSmall : 3 * (u ^ 2 / 6 + rho * L ^ 2) ≤ u ^ 2 := by
    have hcompatSchedule :
        3 * (u ^ 2 / 6 + rho * Lbig ^ 2) ≤ u ^ 2 := by
      simpa only [u, rho, Lbig, B, r] using hcompat
    calc
      3 * (u ^ 2 / 6 + rho * L ^ 2) ≤
          3 * (u ^ 2 / 6 + rho *
            (B + target.coefficientSum +
              frozenResidualNormLogarithmicRadius n (D + 3)) ^ 2) := by
                gcongr
      _ ≤ u ^ 2 := hcompatSchedule
  have htolMono : logarithmicTailTolerance n (D + 3) ≤
      logarithmicTailTolerance n D := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le hlogOne (by linarith)
  have hg : g ≤ q := by
    have hgood' : g < ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) := by
      simpa only [g, B, r, scheduledAdaptedChordGoodEnvironmentFailure] using hgood
    exact hgood'.le.trans (ENNReal.ofReal_le_ofReal htolMono)
  have hfield' :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n r M
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤ q :=
    by simpa only [r, u, q, Lbig, B] using hfield.le
  have hrho' : 0 < rho := by simpa only [rho] using hrho
  have hu' : 0 < u := by simpa only [u, Lbig, B, r] using hu
  have henergy :=
    measure_compactifiedChordConditionalCoefficientEnergy_continuumSmallBall_le_charges
    (n := n) (r := r) (M := M) (N := N) hn0 target delta B D hB hD hlog
      (radius := rho) (t := u ^ 2 / 6) (u := u) hrho' hu'.le hcompatSmall
      (fieldCharge := q) hfield'
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨hquarter, hwidth, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / rho ^ 2) +
        (g + (g + ENNReal.ofReal (logarithmicTailTolerance n D))) + q := henergy
    _ ≤ q + (q + (q + q)) + q := by
      have hcov' : ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / rho ^ 2) ≤ q := hcov.le
      gcongr
    _ = 5 * q := by ring

/-- The exact-energy charge enters the existing five-dimensional volume atlas
to bound the literal kick score at each compactified chord endpoint. The
upper-energy, Taylor, and atlas-margin hypotheses remain explicit inputs. -/
theorem eventually_shellRenewal_actualChordScoreTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let W := fullEntryGaussianOuterThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let L := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n ((D + 1) / 3) / (8 * (1 + L))
        M = r / 4 ∧ 2 * (M + 3) < r ∧
          ∀ (p : CompactifiedChordEndpoint)
            (A H amplitudeCap biasCap radius sigma t : ℝ),
            let energyCeiling :=
              amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
            let upperCharge : ℝ≥0∞ :=
              ENNReal.ofReal (2 * Real.exp
                (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
              ENNReal.ofReal (∑ _k : Fin n,
                2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
              ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
            1 ≤ ((n : ℝ) + 1) * H →
            0 ≤ A → 0 ≤ H → 0 ≤ amplitudeCap → 0 ≤ biasCap → 0 < radius →
            0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling →
            sigma ^ 2 ≤
              ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
                (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 →
            0 ≤ t →
            0 ≤ t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + target.coefficientSum) 1 →
            0 < sigma →
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
              {z | ∑ i, (initialHiddenKickCompactifiedChordScore
                (nonAmplitudeEnvironmentTuple n r z) target.eval
                (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
                p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
              5 * ENNReal.ofReal (logarithmicTailTolerance n D) + upperCharge +
                ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
                  (∑' q : Fin r × {m : ℕ // 0 < m},
                    factorialCauchyThresholdTail q.2).toReal) +
                (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                  ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                    (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
                      n r M A W H (B + target.coefficientSum) 1)))) ^ 5 := by
  obtain ⟨_N, _delta, _hN, _hdelta, htail⟩ :=
    eventually_shellRenewal_compactifiedCoefficientEnergyTail hR hD target
  filter_upwards [htail, eventually_gt_atTop 0] with n htail hn
  obtain ⟨M, hquarter, hwidth, htail⟩ := htail
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let W := fullEntryGaussianOuterThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let L := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n ((D + 1) / 3) / (8 * (1 + L))
  refine ⟨M, ?_⟩
  change M = r / 4 ∧ 2 * (M + 3) < r ∧ _
  refine ⟨?_, hwidth, ?_⟩
  · simpa only [r] using hquarter
  intro p A H amplitudeCap biasCap radius sigma t
  dsimp only
  intro hcenter hA hH hamplitudeCap hbiasCap hradius hT hsigmaSq ht hthreshold hsigma
  let energyCeiling :=
    amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
  let upperCharge : ℝ≥0∞ :=
    ENNReal.ofReal (2 * Real.exp
      (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
    ENNReal.ofReal (∑ _k : Fin n,
      2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
    ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
  have hn0 : n ≠ 0 := by omega
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hfloor : 0 ≤ u ^ 2 / 6 := by positivity
  have hlower :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ q : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              u ^ 2 / 6} ≤
        5 * ENNReal.ofReal (logarithmicTailTolerance n D) := by
    simpa only [r, B, L, u] using htail
  have hupper :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ upperCharge := by
    simpa only [energyCeiling, upperCharge] using
      (measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias
        (M := M) hn0 target p.1.1 p.1.2 hamplitudeCap hbiasCap hradius)
  have hscore := measure_compactifiedChordActualScore_sq_le_of_uniform_energy_tail
    B A W H target p (energyFloor := u ^ 2 / 6)
      (energyCeiling := energyCeiling) (sigma := sigma) (t := t)
      (lowerCharge := 5 * ENNReal.ofReal (logarithmicTailTolerance n D))
      (upperCharge := upperCharge)
      hn0 hcenter hB hA hW hH hwidth hfloor hT hsigmaSq ht hthreshold hsigma hlower hupper
  simpa only [r, B, W, L, u, energyCeiling, upperCharge] using hscore

/-- The reference-field energy schedule passes through the actual-score atlas
with its explicit polynomial singular-value scale.  This discharges the
atlas-margin premises, but the endpoint score threshold and upper-energy
charge are still supplied by the caller; this is not the full uniform kick
lower tail. -/
theorem eventually_shellRenewal_actualChordScoreTail_canonicalSigma
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let W := fullEntryGaussianOuterThreshold n r
          (logarithmicTailTolerance n (D + 5))
        let L := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n ((D + 1) / 3) / (8 * (1 + L))
        M = r / 4 ∧ 2 * (M + 3) < r ∧
          ∀ (p : CompactifiedChordEndpoint) (A H amplitudeCap biasCap radius t : ℝ),
            let energyCeiling :=
              amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
            let upperCharge : ℝ≥0∞ :=
              ENNReal.ofReal (2 * Real.exp
                (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
              ENNReal.ofReal (∑ _k : Fin n,
                2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
              ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
            1 ≤ ((n : ℝ) + 1) * H →
            0 ≤ A → 0 ≤ H → 0 < amplitudeCap → 0 ≤ biasCap →
            0 < radius → 0 ≤ t →
            0 ≤ t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + target.coefficientSum) 1 →
            let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
              {z | ∑ i, (initialHiddenKickCompactifiedChordScore
                (nonAmplitudeEnvironmentTuple n r z) target.eval
                (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
                p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
              5 * ENNReal.ofReal (logarithmicTailTolerance n D) + upperCharge +
                ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
                  (∑' q : Fin r × {m : ℕ // 0 < m},
                    factorialCauchyThresholdTail q.2).toReal) +
                (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                  ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                    (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
                      n r M A W H (B + target.coefficientSum) 1)))) ^ 5 := by
  have htail := eventually_shellRenewal_actualChordScoreTail hR hD target
  filter_upwards [htail, eventually_gt_atTop (1 : ℕ)] with n htail hn
  dsimp only at htail ⊢
  obtain ⟨M, hquarter, hwidth, hscore⟩ := htail
  refine ⟨M, ?_⟩
  refine ⟨hquarter, hwidth, ?_⟩
  intro p A H amplitudeCap biasCap radius t hcenter hA hH hampitudeCap
    hbiasCap hradius ht hthreshold
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let W := fullEntryGaussianOuterThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let L := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n ((D + 1) / 3) / (8 * (1 + L))
  let energyCeiling :=
    amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
  let sigma := compactifiedChordActualScorePolynomialSigma r u energyCeiling
  have hr : 1 ≤ r := by omega
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hu : 0 < u := by
    dsimp only [u]
    exact div_pos (logarithmicTailTolerance_pos hn ((D + 1) / 3)) (by positivity)
  have henergy : 0 < energyCeiling := by
    dsimp only [energyCeiling]
    have hbase : 0 < biasCap + target.coefficientSum + radius := by
      have hnonneg : 0 ≤ biasCap + target.coefficientSum :=
        add_nonneg hbiasCap target.coefficientSum_nonneg
      linarith
    exact mul_pos (pow_pos hampitudeCap 2) (sq_pos_of_pos hbase)
  have hcal := compactifiedChordActualScorePolynomialSigma_calibration
    hr hu henergy
  have hsigma : 0 < sigma := by simpa only [sigma] using hcal.1
  have hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * (u ^ 2 / 6)) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 := by
    simpa only [sigma] using hcal.2.1
  have hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling := by
    simpa only [sigma] using hcal.2.2
  have hresult := hscore p A H amplitudeCap biasCap radius sigma t
    hcenter hA hH hampitudeCap.le hbiasCap hradius hT hsigmaSq ht hthreshold hsigma
  simpa only [r, B, W, L, u, energyCeiling, sigma] using hresult

#print axioms eventually_shellRenewal_actualChordScoreTail
#print axioms eventually_shellRenewal_actualChordScoreTail_canonicalSigma
#print axioms eventually_shellRenewal_compactifiedCoefficientEnergyTail

#print axioms eventually_shellRenewal_cubicExactEnergySchedule

/-- On the common factorial-good event and the node's frozen-energy band,
the literal compactified score pays only the fifth-power atlas charge. -/
theorem measure_initialHiddenKickCompactifiedChordScore_restrictedNode_le
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    {delta energyFloor energyCeiling sigma t : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hdelta : 0 < delta)
    (hsmall : delta ≤ 20 * (r : ℝ))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    let L := factorialCauchyAllOrderCalibrationAmplitude r delta
    let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
    let G := initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      energyFloor energyCeiling
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ∩
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G ∩ good) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1)))) ^ 5 := by
  let L := factorialCauchyAllOrderCalibrationAmplitude r delta
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  let v := outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y
  let G := initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
    n r M target.eval v energyFloor energyCeiling
  let epsilon := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r M A L W H (B + target.coefficientSum) 1
  have hL : 1 ≤ L := one_le_factorialCauchyAllOrderCalibrationAmplitude hr hdelta hsmall
  have hsection : ∀ z ∈ good, ∀ j : Fin 5, ∀ u ∈ Icc (-1 : ℝ) 1,
      |v (outerWeightMatrixEnvironmentTuple n r z) j u| ≤ 1 := by
    intro z hz j u _
    have hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1 := by
      apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
      apply basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      exact fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz.1
    simp only [v, outerWeightMatrixEnvironmentCompactifiedChordSectionFamily]
    rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y z]
    exact abs_innerKernelCompactifiedChord_le_one (decodeInitialization z).1
      (Nat.pos_of_ne_zero hn) hfrequency x y u
  have hG : MeasurableSet G := by
    dsimp only [G, v]
    exact measurableSet_initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      target.continuous_eval
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y j)
      energyFloor energyCeiling
  have hperturb : ∀ z ∈ good,
      ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r), ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target.eval v
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
          initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
            n r M 5 target.eval v
              (outerWeightNormalCoordinateTuple r
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤
          epsilon := by
    intro z hz k i
    have hz' : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
        n r B A W H L := by simpa only [good] using hz
    simpa only [epsilon, initializationEnvironmentDependentActualHiddenKickScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
      initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple] using
      (
  abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_scaledFactorialCandidate_le
        B A W H (B + target.coefficientSum) 1 hL hcenter hW
        (add_nonneg hB target.coefficientSum_nonneg) hz' M target.eval v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
        target.continuous_eval
        (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y e j)
        (fun u hu ↦
          fullEntryEvent_abs_initialResidualOffset_le_target_envelope B A W H z hz'.1
            target.eval (fun s ↦ by
              simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
                target.norm_eval_le_coefficient_sum s) u)
        (hsection z hz') i).trans
        (fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
          B A W H (B + target.coefficientSum) 1 hA hW hH
          (add_nonneg hB target.coefficientSum_nonneg) (by norm_num) hL z hz'.1 M)
  have hbox : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target.eval v G t ∩ good) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + epsilon)))) ^ 5 := by
    exact measure_envActual_commonSectionVolumeAtlasBox_inter_good_le_of_perturbation
      v target.continuous_eval
      (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 x y e j)
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 x y j)
      (by intro e i j; rfl) hrank G hG good
      hperturb henergyFloor
      (fun ep hep ↦ commonSectionEnergyFloor_of_mem_energyBand
        n r M target.eval v energyFloor energyCeiling ep hep)
      (fun ep hep ↦ commonSectionEnergyCeiling_of_mem_energyBand
        n r M target.eval v energyFloor energyCeiling ep hep)
      hT hsigmaSq (by simpa only [epsilon] using hthreshold) hsigma
  dsimp only
  exact measure_initialHiddenKickCompactifiedChordScore_sum_sq_inter_energyEvent_inter_good_le
    target.eval x y G good ht hbox

#print axioms measure_initialHiddenKickCompactifiedChordScore_restrictedNode_le

/-- The same node charge holds directly on the endpoint-uniform shared event;
no global failure probability appears inside the node estimate. -/
theorem measure_initialHiddenKickCompactifiedChordScore_inter_sharedEnergyBand_le
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (p : CompactifiedChordEndpoint)
    {delta energyFloor amplitudeCap residualCap sigma t : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hdelta : 0 < delta)
    (hsmall : delta ≤ 20 * (r : ℝ))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * residualCap ^ 2))
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * residualCap ^ 2)) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    let L := factorialCauchyAllOrderCalibrationAmplitude r delta
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ∩
        initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
          energyFloor amplitudeCap residualCap B A W H L) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1)))) ^ 5 := by
  let L := factorialCauchyAllOrderCalibrationAmplitude r delta
  let G := initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
    n r M target.eval
    (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
    energyFloor (amplitudeCap ^ 2 * residualCap ^ 2)
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  have hsubset := initializationCompactifiedActualScoreSharedEnergyBandEvent_subset_node_band
    (n := n) (r := r) (M := M) hn target energyFloor amplitudeCap residualCap B A W H L
      hamplitudeCap p
  have hnode := measure_initialHiddenKickCompactifiedChordScore_restrictedNode_le
    B A W H M target p.1.1 p.1.2 hn hr hdelta hsmall hcenter
    hB hA hW hH hrank henergyFloor hT hsigmaSq ht hthreshold hsigma
  dsimp only at hnode ⊢
  rw [Set.inter_assoc] at hnode
  exact (measure_mono (Set.inter_subset_inter_right _ hsubset)).trans hnode

#print axioms measure_initialHiddenKickCompactifiedChordScore_inter_sharedEnergyBand_le

/-- The continuum exact-score small event is bounded by one shared-event
failure and the fifth-power atlas charge times the two-dimensional grid size. -/
theorem measure_compactifiedExactScoreEndpointSmallEvent_le_sharedEnergyBand_atlas
    {n r M N : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    {delta energyFloor amplitudeCap residualCap sigma u : ℝ}
    (hn : 0 < n) (hr : r ≠ 0) (hN : 0 < N)
    (hdelta : 0 < delta) (hsmall : delta ≤ 20 * (r : ℝ))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * residualCap ^ 2))
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * residualCap ^ 2)) ^ 4)
    (ht : 0 ≤ u + Real.sqrt (r : ℝ) *
      ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N))
    (hthreshold : 0 ≤ u + Real.sqrt (r : ℝ) *
      ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N) +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    let L := factorialCauchyAllOrderCalibrationAmplitude r delta
    let shared := initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
      energyFloor amplitudeCap residualCap B A W H L
    let t := u + Real.sqrt (r : ℝ) *
      ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target u) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (shared ∩ fullEntryEvent n r B A W H)ᶜ +
        ((N + 1) ^ 2 : ℝ≥0∞) *
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                n r M A L W H (B + target.coefficientSum) 1)))) ^ 5 := by
  let L := factorialCauchyAllOrderCalibrationAmplitude r delta
  let shared := initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
    energyFloor amplitudeCap residualCap B A W H L
  let t := u + Real.sqrt (r : ℝ) *
    ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N)
  let charge : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
        (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M A L W H (B + target.coefficientSum) 1)))) ^ 5
  have hnode : ∀ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (shared ∩ fullEntryEvent n r B A W H ∩
          compactifiedExactScoreGridNodeSmallEvent B A W target u p) ≤ charge := by
    intro p
    let endpoint := compactifiedChordEndpointGridPoint hN p
    have hfixed := measure_initialHiddenKickCompactifiedChordScore_inter_sharedEnergyBand_le
      B A W H M target endpoint (Nat.ne_of_gt hn) hr hdelta hsmall hcenter
      hB hA hW hH hrank henergyFloor hamplitudeCap hT hsigmaSq ht hthreshold hsigma
    have hsubset : shared ∩ fullEntryEvent n r B A W H ∩
        compactifiedExactScoreGridNodeSmallEvent B A W target u p ⊆
        {z | ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            endpoint.1.1 endpoint.1.2 i) ^ 2 ≤ t ^ 2} ∩ shared := by
      intro z hz
      refine ⟨?_, hz.1.1⟩
      have hnorm : ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            endpoint.1.1 endpoint.1.2‖ ≤ t := by
        simpa only [endpoint, compactifiedChordEndpointGridPoint,
          compactifiedExactScoreGridNodeSmallEvent, t, Set.mem_ofPred_eq] using hz.2
      have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      simpa only [Set.mem_ofPred_eq,
        norm_initialHiddenKickCompactifiedChordScoreEuclideanVector,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hsquare
    exact (measure_mono hsubset).trans (by simpa only [endpoint, shared, L, charge, t]
      using hfixed)
  dsimp only
  exact measure_compactifiedExactScoreEndpointSmallEvent_le_of_grid_uniform_on_shared_event
    B A W H hB hA hW target hn hN u shared charge hnode

#print axioms measure_compactifiedExactScoreEndpointSmallEvent_le_sharedEnergyBand_atlas

/-- The selected fine schedule supplies the paper's exact-score tail and a
shrinking strict-reference covariance shell. This is the covariance-shell
component of `lem: readable shell renewal`; the kick-coordinate and higher
derivative estimates in the full TeX lemma remain separate components. -/
theorem eventually_shellRenewal_fineStrictReferenceCovarianceLedger
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let M := generalDeltaStrictTailDegree n r
        (logarithmicTailTolerance n (D + 5)) 1 (1 / (n : ℝ) ^ 20)
      let shell := strictLocalizedCovarianceFineShrinkingEnvironmentShell
        target Dnet R D n
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreEndpointSmallEvent target
            (logarithmicTailTolerance n (D + 4))) ≤
        ENNReal.ofReal (9 * logarithmicTailTolerance n D) ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | initializationActualStrictEnvironmentHigh M 0 z ∉ shell} ≤
        ENNReal.ofReal (10 * logarithmicTailTolerance n D) ∧
      MeasurableSet shell ∧
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
        (e, high) ∈ shell →
          ‖finiteSourceFeatureCovariance
            (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
              (etaKick n r expansion) e high)‖ ≤ logarithmicTailTolerance n 2 / 64 := by
  obtain ⟨_, _, _, _, hscore⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
      hR hD target
  have hfailure := eventually_measure_fineShrinkingEnvironmentShell_failure_le_tenLogTail
    target Dnet hR hD
  have hcovariance := eventually_fineShrinkingEnvironmentShell_covariance_le_inverseLogSq
    target Dnet hR hD
  have hmeasurable := measurableSet_strictLocalizedCovarianceFineShrinkingEnvironmentShell
    target Dnet R D
  filter_upwards [hscore, hfailure, hcovariance] with n hscore hfailure hcovariance
  dsimp only at hscore hfailure hcovariance ⊢
  refine ⟨hscore, hfailure, hmeasurable n, ?_⟩
  exact hcovariance

end

end MMNNTrain
