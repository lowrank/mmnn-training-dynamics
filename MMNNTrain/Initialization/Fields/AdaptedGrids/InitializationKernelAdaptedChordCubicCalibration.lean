import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordContinuumCanonicalMesh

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
      _ ≤ 1 * q :=
        mul_le_mul_of_nonneg_right hq2 hq.le
      _ = q := one_mul _
  exact ⟨hu, huR, hcubic⟩

/-- The same normalized threshold also records the cubic-scale bound needed
when a three-dimensional small ball pays the inverse-logarithmic failure budget. -/
theorem radiusNormalizedCubicSmallBall_calibration_cube
    {R q : ℝ} (hR : 1 / 2 ≤ R) (hq : 0 < q) (hqOne : q ≤ 1) :
    let u := q / (8 * (1 + R))
    0 < u ∧ 3 * u / 2 ≤ R ∧ R ^ 2 * (3 * u / 2) ^ 3 ≤ q ^ 3 := by
  let u := q / (8 * (1 + R))
  have hcal := radiusNormalizedCubicSmallBall_calibration hR hq hqOne
  have hRnonneg : 0 ≤ R := by linarith
  have hden : 0 < 1 + R := by linarith
  have hRtwo : R ^ 2 ≤ (1 + R) ^ 2 := by nlinarith
  have hdenPow : (1 + R) ^ 2 ≤ (1 + R) ^ 3 := by
    nlinarith [mul_nonneg hRnonneg (sq_nonneg (1 + R))]
  have hratio : R ^ 2 / (1 + R) ^ 3 ≤ 1 := by
    apply (div_le_one (by positivity)).2
    exact le_trans hRtwo hdenPow
  have hqDiv : 0 ≤ q / (1 + R) := div_nonneg hq.le (by positivity)
  have hfactor : (3 / 16 : ℝ) * (q / (1 + R)) ≤ q / (1 + R) := by
    nlinarith
  have hfactor_nonneg : 0 ≤ (3 / 16 : ℝ) * (q / (1 + R)) :=
    mul_nonneg (by norm_num) hqDiv
  have hfactor_cube :
      ((3 / 16 : ℝ) * (q / (1 + R))) ^ 3 ≤ (q / (1 + R)) ^ 3 :=
    pow_le_pow_left₀ hfactor_nonneg hfactor 3
  have hformula : 3 * u / 2 = (3 / 16 : ℝ) * (q / (1 + R)) := by
    dsimp only [u]
    field_simp
    ring
  have hcubic : R ^ 2 * (3 * u / 2) ^ 3 ≤ q ^ 3 := by
    rw [hformula]
    calc
      R ^ 2 * ((3 / 16 : ℝ) * (q / (1 + R))) ^ 3 ≤
          R ^ 2 * (q / (1 + R)) ^ 3 :=
        mul_le_mul_of_nonneg_left hfactor_cube (sq_nonneg R)
      _ = (R ^ 2 / (1 + R) ^ 3) * q ^ 3 := by
        field_simp [ne_of_gt hden]
      _ ≤ 1 * q ^ 3 := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = q ^ 3 := one_mul _
  exact ⟨hcal.1, hcal.2.1, hcubic⟩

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

/-- A cubic-calibrated continuum small-ball tail. The field threshold loses
only one third of the probability exponent, up to the slowly growing radius. -/
theorem eventually_frozenReferenceCosineCompactifiedField_cubicScaleSmallBall
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ M : ℕ,
        let r := logarithmicHiddenRank R n
        let B := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n (D + 4))
        let radius := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 2)
        let q := logarithmicTailTolerance n ((D + 1) / 3)
        let u := q / (8 * (1 + radius))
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
    (1 + C) D (by positivity)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < (D + 1) / 3 by positivity) (by norm_num : (0 : ℝ) < 1)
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
  let q := logarithmicTailTolerance n ((D + 1) / 3)
  let q₁ := logarithmicTailTolerance n (D + 1)
  let u := q / (8 * (1 + radius))
  have hlogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hradius : 1 / 2 ≤ radius := by
    have hres := frozenResidualNormLogarithmicRadius_ge_half
      (show 0 ≤ D + 2 by linarith) hlog
    dsimp only [radius]
    linarith [target.coefficientSum_nonneg]
  have hq : 0 < q := logarithmicTailTolerance_pos hn ((D + 1) / 3)
  have hq₁ : 0 < q₁ := logarithmicTailTolerance_pos hn (D + 1)
  have hqCube : q ^ 3 = q₁ := by
    dsimp only [q, q₁, logarithmicTailTolerance]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogPos.le]
    congr 1
    ring
  have hcal := radiusNormalizedCubicSmallBall_calibration_cube hradius hq hqOne.le
  have hu : 0 < u := hcal.1
  have huR : 3 * u / 2 ≤ radius := hcal.2.1
  have hcubic : radius ^ 2 * (3 * u / 2) ^ 3 ≤ q₁ := by
    rw [← hqCube]
    exact hcal.2.2
  have hM' :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            ‖frozenReferenceCosineCompactifiedField n r M
              (nonAmplitudeEnvironmentTuple n r z) target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
        ENNReal.ofReal q₁ + ENNReal.ofReal
          (C * radius ^ 2 * (3 * u / 2) ^ 3) := by
    have huR' : 3 * u / 2 ≤
        fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 1 + 3)) + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 1 + 1) := by
      simpa only [B, radius, show D + 1 + 3 = D + 4 by ring,
        show D + 1 + 1 = D + 2 by ring] using huR
    have h := hM u hu huR'
    simpa only [r, B, radius, C, show D + 1 + 3 = D + 4 by ring,
      show D + 1 + 1 = D + 2 by ring] using h
  have hCubicBound : C * radius ^ 2 * (3 * u / 2) ^ 3 ≤ C * q₁ := by
    calc
      C * radius ^ 2 * (3 * u / 2) ^ 3 =
          C * (radius ^ 2 * (3 * u / 2) ^ 3) := by ring
      _ ≤ C * q₁ := mul_le_mul_of_nonneg_left hcubic hC
  have hsum : ENNReal.ofReal q₁ + ENNReal.ofReal (C * q₁) =
      ENNReal.ofReal ((1 + C) * q₁) := by
    rw [← ENNReal.ofReal_add hq₁.le (mul_nonneg hC hq₁.le)]
    congr 1
    ring
  have hfinal : ENNReal.ofReal ((1 + C) * q₁) <
      ENNReal.ofReal (logarithmicTailTolerance n D) := by
    exact (ENNReal.ofReal_lt_ofReal_iff (logarithmicTailTolerance_pos hn D)).mpr
      (by simpa only [q₁] using hscale)
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨hu, ?_⟩
  calc
    _ ≤ ENNReal.ofReal q₁ + ENNReal.ofReal
        (C * radius ^ 2 * (3 * u / 2) ^ 3) := hM'
    _ ≤ ENNReal.ofReal q₁ + ENNReal.ofReal (C * q₁) :=
      add_le_add le_rfl (ENNReal.ofReal_le_ofReal hCubicBound)
    _ = ENNReal.ofReal ((1 + C) * q₁) := hsum
    _ < ENNReal.ofReal (logarithmicTailTolerance n D) := hfinal

#print axioms radiusNormalizedCubicSmallBall_calibration_cube
#print axioms eventually_frozenReferenceCosineCompactifiedField_cubicScaleSmallBall

end

end MMNNTrain
