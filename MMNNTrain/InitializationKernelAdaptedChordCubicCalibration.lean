import MMNNTrain.InitializationKernelAdaptedChordContinuumCanonicalMesh

/-!
# Radius-normalized cubic small-ball calibration

Dividing the target inverse-log tolerance by the residual radius controls
the cubic term without separately estimating the Gaussian bias quantile.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The radius-normalized threshold lies inside the small-ball theorem's
admissible range and makes the radius-weighted cubic factor at most `q`. -/
theorem radiusNormalizedCubicSmallBall_calibration
    {R q : ℝ} (hR : 1 / 2 ≤ R) (hq : 0 < q) (hqOne : q ≤ 1) :
    let u := q / (8 * (1 + R))
    0 < u ∧ 3 * u / 2 ≤ R ∧ R ^ 2 * (3 * u / 2) ^ 3 ≤ q := by
  let u := q / (8 * (1 + R))
  have hden : 0 < 1 + R := by linarith
  have hu : 0 < u := div_pos hq (by positivity)
  have huUpper : u ≤ 1 / 8 := by
    dsimp only [u]
    apply (div_le_iff₀ (by positivity : 0 < 8 * (1 + R))).mpr
    nlinarith
  have huR : 3 * u / 2 ≤ R := by linarith
  have hunit : 3 * u / 2 ≤ q / (1 + R) := by
    dsimp only [u]
    have heq : 3 * (q / (8 * (1 + R))) / 2 = (3 / 16) * (q / (1 + R)) := by
      field_simp
      norm_num
    rw [heq]
    have hqdiv : 0 ≤ q / (1 + R) := div_nonneg hq.le hden.le
    nlinarith
  have hRsq : R ^ 2 ≤ (1 + R) ^ 2 := by nlinarith
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hcubic : R ^ 2 * (3 * u / 2) ^ 3 ≤ q := by
    calc
      R ^ 2 * (3 * u / 2) ^ 3 ≤
          (1 + R) ^ 2 * (q / (1 + R)) ^ 3 := by gcongr
      _ = q ^ 3 / (1 + R) := by field_simp
      _ ≤ q ^ 3 := (div_le_iff₀ hden).mpr (by nlinarith [pow_nonneg hq.le 3])
      _ = q ^ 2 * q := by ring
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right hq2 hq.le
      _ = q := one_mul _
  exact ⟨hu, huR, hcubic⟩

/-- The logarithmic residual radius is uniformly above one half once
`log n > 1`; the positive `1/3` trace term already suffices. -/
theorem frozenResidualNormLogarithmicRadius_ge_half
    {n : ℕ} {D : ℝ} (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ)) :
    (1 / 2 : ℝ) ≤ frozenResidualNormLogarithmicRadius n D := by
  have hll : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog.le
  have hsq := frozenResidualNormLogarithmicRadius_sq hD hlog
  have hnonneg := frozenResidualNormLogarithmicRadius_nonneg n D
  have hprod : 0 ≤ D * Real.log (Real.log (n : ℝ)) := mul_nonneg hD hll
  nlinarith

/-- A radius-normalized inverse-log threshold absorbs the explicit cubic
term, giving a pure inverse-log continuum weighted-field small-ball rate at
logarithmic hidden rank. -/
theorem eventually_frozenReferenceCosineCompactifiedField_pureLogarithmicSmallBall
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 4))
        let radius := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 2)
        let u := logarithmicTailTolerance n (D + 1) / (8 * (1 + radius))
        0 < u ∧
          (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
            {z | ∃ p : CompactifiedChordEndpoint,
              ‖frozenReferenceCosineCompactifiedField n r M
                (nonAmplitudeEnvironmentTuple n r z) target
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} <
            ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨sigma, hsigma, htail⟩ :=
    exists_eventually_frozenReferenceCosineCompactifiedField_continuumSmallBall_tail
      hR (show 0 ≤ D + 1 by linarith) target
  let C : ℝ := 256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (1 + C) D (by linarith)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 1 by linarith) zero_lt_one
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    hlogAtTop.eventually (eventually_gt_atTop 1)
  filter_upwards [htail, hscale, hqOne, hlog, eventually_gt_atTop (1 : ℕ)]
    with n htail hscale hqOne hlog hn
  obtain ⟨M, hM⟩ := htail
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 4))
  let radius := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 2)
  let q := logarithmicTailTolerance n (D + 1)
  let u := q / (8 * (1 + radius))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hradius : 1 / 2 ≤ radius := by
    have hres := frozenResidualNormLogarithmicRadius_ge_half
      (show 0 ≤ D + 2 by linarith) hlog
    dsimp only [radius]
    have hcoeff := target.coefficientSum_nonneg
    linarith
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 1)
  have hqOne' : q ≤ 1 := hqOne.le
  have hcal := radiusNormalizedCubicSmallBall_calibration hradius hq hqOne'
  have hu : 0 < u := hcal.1
  have huR : 3 * u / 2 ≤ radius := hcal.2.1
  have hcubic : radius ^ 2 * (3 * u / 2) ^ 3 ≤ q := hcal.2.2
  have hM' :
      (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n r M
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
        ENNReal.ofReal q + ENNReal.ofReal (C * radius ^ 2 * (3 * u / 2) ^ 3) := by
    have hraw := hM u hu
    have hbound : 3 * u / 2 ≤
        fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 1 + 3)) + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 1 + 1) := by
      simpa only [radius, B, r, show D + 1 + 3 = D + 4 by ring,
        show D + 1 + 1 = D + 2 by ring] using huR
    simpa only [r, B, radius, q, C,
      show D + 1 + 3 = D + 4 by ring,
      show D + 1 + 1 = D + 2 by ring] using hraw hbound
  have hCubicBound : C * radius ^ 2 * (3 * u / 2) ^ 3 ≤ C * q := by
    calc
      C * radius ^ 2 * (3 * u / 2) ^ 3 =
          C * (radius ^ 2 * (3 * u / 2) ^ 3) := by ring
      _ ≤ C * q := mul_le_mul_of_nonneg_left hcubic hC
  have hsum : ENNReal.ofReal q + ENNReal.ofReal (C * q) =
      ENNReal.ofReal ((1 + C) * q) := by
    rw [← ENNReal.ofReal_add hq.le (mul_nonneg hC hq.le)]
    congr 1
    ring
  have hfinal : ENNReal.ofReal ((1 + C) * q) <
      ENNReal.ofReal (logarithmicTailTolerance n D) :=
    (ENNReal.ofReal_lt_ofReal_iff (logarithmicTailTolerance_pos hn D)).mpr
      (by simpa only [q] using hscale)
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨hu, ?_⟩
  calc
    _ ≤ ENNReal.ofReal q + ENNReal.ofReal (C * radius ^ 2 * (3 * u / 2) ^ 3) := hM'
    _ ≤ ENNReal.ofReal q + ENNReal.ofReal (C * q) :=
      add_le_add le_rfl (ENNReal.ofReal_le_ofReal hCubicBound)
    _ = ENNReal.ofReal ((1 + C) * q) := hsum
    _ < ENNReal.ofReal (logarithmicTailTolerance n D) := hfinal

end

end MMNNTrain
