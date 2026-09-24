import MMNNTrain.InitializationKernelAdaptedChordCubicCalibration

/-!
# Shared logarithmic-rank environment and field tail

The scheduled environment and the continuum reference field use the same
finite grid witness at the radius-normalized small-ball threshold.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- One scheduled grid controls both the good-environment failure and the
radius-normalized reference-field small-ball event. -/
theorem exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank_quarterRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < N ∧ 0 < delta ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          M = r / 4 ∧
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 5))
          let radius := B + target.coefficientSum +
            frozenResidualNormLogarithmicRadius n (D + 3)
          let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + radius))
          scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B <
              ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) ∧
            (initializationProbabilitySpace n r :
                Measure (InitializationCoordinate n r → ℝ))
              {z | ∃ p : CompactifiedChordEndpoint,
                ‖frozenReferenceCosineCompactifiedField n r M
                  (nonAmplitudeEnvironmentTuple n r z) target
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} <
              ENNReal.ofReal (logarithmicTailTolerance n (D + 1)) := by
  obtain ⟨d, N, _delta, _rho, hd, hN, hmesh, _hdelta, _hdeltaOne, _hrho,
      hgood⟩ := exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank_quarterRank
        hR (show 0 ≤ D + 3 by linarith)
  let floor : ℝ := d / (2 * 3 ^ 5)
  let sigma : ℝ := Real.sqrt ((floor / 2) / 5 ^ 4)
  let C : ℝ := 256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5
  have hfloor : 0 < floor := by dsimp only [floor]; positivity
  have hsigma : 0 < sigma := Real.sqrt_pos.2 (by positivity)
  have hsigmaSq : sigma ^ 2 ≤ (floor / 2) / 5 ^ 4 := by
    dsimp only [sigma]
    rw [Real.sq_sqrt (by positivity)]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (5 + C) (D + 1) (by linarith)
  have hmono := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 (D + 2) (by norm_num)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 2 by linarith) zero_lt_one
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    hlogAtTop.eventually (eventually_gt_atTop 1)
  refine ⟨N, floor, hN, hfloor, ?_⟩
  filter_upwards [hgood, hscale, hmono, hqOne, hlog, eventually_gt_atTop (1 : ℕ)]
    with n hgood hscale hmono hqOne hlog hn
  obtain ⟨M, hquarter, hwidth, hM⟩ := hgood
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let radius := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let q := logarithmicTailTolerance n (D + 2)
  let q₃ := logarithmicTailTolerance n (D + 3)
  let u := q / (8 * (1 + radius))
  let g := scheduledAdaptedChordGoodEnvironmentFailure n r M N floor B
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hradius : 1 / 2 ≤ radius := by
    have hres := frozenResidualNormLogarithmicRadius_ge_half
      (show 0 ≤ D + 3 by linarith) hlog
    have hcoeff := target.coefficientSum_nonneg
    dsimp only [radius]
    linarith
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 2)
  have hcal := radiusNormalizedCubicSmallBall_calibration hradius hq hqOne.le
  have hu : 0 < u := hcal.1
  have huR : 3 * u / 2 ≤ radius := hcal.2.1
  have hcubic : radius ^ 2 * (3 * u / 2) ^ 3 ≤ q := hcal.2.2
  have hq₃ : q₃ ≤ q := by
    simpa only [q₃, q, one_mul, show D + 2 + 1 = D + 3 by ring] using hmono.le
  have hg : g ≤ ENNReal.ofReal q := by
    exact (by
      have hg₃ : g < ENNReal.ofReal q₃ := by
        simpa only [g, q₃, floor, B, r,
          scheduledAdaptedChordGoodEnvironmentFailure,
          show D + 3 + 2 = D + 5 by ring] using hM
      exact hg₃.le.trans (ENNReal.ofReal_le_ofReal hq₃))
  have hraw := measure_frozenReferenceCosineCompactifiedField_continuumSmallBall_le_canonical
    (n := n) (r := r) (M := M) (N := N) hn0 hN target hfloor hmesh
      hsigma hsigmaSq hB (show 0 ≤ D + 3 by linarith) hlog hu huR
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [r] using hquarter
  · simpa only [r] using hwidth
  · constructor
    · simpa only [g, q₃, floor, B, r,
        scheduledAdaptedChordGoodEnvironmentFailure,
        show D + 3 + 2 = D + 5 by ring] using hM
    · have hCubicBound : C * radius ^ 2 * (3 * u / 2) ^ 3 ≤ C * q := by
        calc
          C * radius ^ 2 * (3 * u / 2) ^ 3 =
              C * (radius ^ 2 * (3 * u / 2) ^ 3) := by ring
          _ ≤ C * q := mul_le_mul_of_nonneg_left hcubic hC
      have hfinal : ENNReal.ofReal ((5 + C) * q) <
          ENNReal.ofReal (logarithmicTailTolerance n (D + 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff
          (logarithmicTailTolerance_pos hn (D + 1))).mpr
            (by simpa only [q, show D + 1 + 1 = D + 2 by ring] using hscale)
      have hsum : (5 : ENNReal) * ENNReal.ofReal q + ENNReal.ofReal (C * q) =
          ENNReal.ofReal ((5 + C) * q) := by
        rw [show (5 : ENNReal) = ENNReal.ofReal 5 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      calc
        _ ≤ g + (g + ENNReal.ofReal q₃) +
            (g + (ENNReal.ofReal q₃ +
              ENNReal.ofReal (C * radius ^ 2 * (3 * u / 2) ^ 3))) := by
                simpa only [g, q₃, C, radius, B, r, floor] using hraw
        _ ≤ ENNReal.ofReal q + (ENNReal.ofReal q + ENNReal.ofReal q) +
            (ENNReal.ofReal q + (ENNReal.ofReal q + ENNReal.ofReal (C * q))) := by
              gcongr
        _ = ENNReal.ofReal ((5 + C) * q) := by
          calc
            _ = (5 : ENNReal) * ENNReal.ofReal q + ENNReal.ofReal (C * q) := by ring
            _ = _ := hsum
        _ < _ := hfinal

/-- The shared environment and reference-field tail with its original
width-only witness interface. -/
theorem exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank_with_width
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < N ∧ 0 < delta ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 5))
          let radius := B + target.coefficientSum +
            frozenResidualNormLogarithmicRadius n (D + 3)
          let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + radius))
          scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B <
              ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) ∧
            (initializationProbabilitySpace n r :
                Measure (InitializationCoordinate n r → ℝ))
              {z | ∃ p : CompactifiedChordEndpoint,
                ‖frozenReferenceCosineCompactifiedField n r M
                  (nonAmplitudeEnvironmentTuple n r z) target
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} <
              ENNReal.ofReal (logarithmicTailTolerance n (D + 1)) := by
  obtain ⟨N, delta, hN, hdelta, htail⟩ :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank_quarterRank
      hR hD target
  refine ⟨N, delta, hN, hdelta, ?_⟩
  filter_upwards [htail] with n hn
  obtain ⟨M, _hquarter, hwidth, hgood, hfield⟩ := hn
  exact ⟨M, hwidth, hgood, hfield⟩

/-- One scheduled grid controls both the good-environment failure and the
radius-normalized reference-field small-ball event. -/
theorem exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < N ∧ 0 < delta ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 5))
          let radius := B + target.coefficientSum +
            frozenResidualNormLogarithmicRadius n (D + 3)
          let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + radius))
          scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B <
              ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) ∧
            (initializationProbabilitySpace n r :
                Measure (InitializationCoordinate n r → ℝ))
              {z | ∃ p : CompactifiedChordEndpoint,
                ‖frozenReferenceCosineCompactifiedField n r M
                  (nonAmplitudeEnvironmentTuple n r z) target
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} <
              ENNReal.ofReal (logarithmicTailTolerance n (D + 1)) := by
  obtain ⟨N, delta, hN, hdelta, htail⟩ :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank_with_width
      hR hD target
  refine ⟨N, delta, hN, hdelta, ?_⟩
  filter_upwards [htail] with n htail
  obtain ⟨M, _hwidth, hgood, hfield⟩ := htail
  exact ⟨M, hgood, hfield⟩

#print axioms exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank_quarterRank

end

end MMNNTrain
