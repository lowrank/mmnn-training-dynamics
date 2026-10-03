import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordCubicCalibration

/-!
# Shared logarithmic-rank environment and field tail

The scheduled environment and the continuum reference field use the same
finite grid witness at the radius-normalized small-ball threshold.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A single scheduled environment witness and a cubic small-ball exponent
can be calibrated independently. The two strict exponent margins are exactly
what the continuum field estimate needs: one for its cubic term and one for
absorbing its fixed prefactor into the target inverse-log charge. -/
theorem exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicExponent
    {R D S E : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hTargetMargin : D + 1 ≤ S) (hCubicMargin : D + 1 ≤ 3 * E)
    (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < N ∧ 0 < delta ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          M = r / 4 ∧
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (S + 2))
          let radius := B + target.coefficientSum +
            frozenResidualNormLogarithmicRadius n S
          let u := logarithmicTailTolerance n E / (8 * (1 + radius))
          scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B <
              ENNReal.ofReal (logarithmicTailTolerance n S) ∧
            (initializationProbabilitySpace n r :
                Measure (InitializationCoordinate n r → ℝ))
              {z | ∃ p : CompactifiedChordEndpoint,
                ‖frozenReferenceCosineCompactifiedField n r M
                  (nonAmplitudeEnvironmentTuple n r z) target
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} <
              ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hS : 0 ≤ S := by linarith
  have hE : 0 < E := by nlinarith
  obtain ⟨d, N, _delta, _rho, hd, hN, hmesh, _hdelta, _hdeltaOne, _hrho,
      hgood⟩ :=
    exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank_quarterRank
      hR hS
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
    (5 + C) D (by linarith)
  have hqOne := eventually_logarithmicTailTolerance_lt hE zero_lt_one
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    hlogAtTop.eventually (eventually_gt_atTop 1)
  refine ⟨N, floor, hN, hfloor, ?_⟩
  filter_upwards [hgood, hscale, hqOne, hlog, eventually_gt_atTop (1 : ℕ)]
    with n hgood hscale hqOne hlog hn
  obtain ⟨M, hquarter, hwidth, hM⟩ := hgood
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (S + 2))
  let radius := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n S
  let q := logarithmicTailTolerance n E
  let qTarget := logarithmicTailTolerance n (D + 1)
  let qRadius := logarithmicTailTolerance n S
  let u := q / (8 * (1 + radius))
  let g := scheduledAdaptedChordGoodEnvironmentFailure n r M N floor B
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hradius : 1 / 2 ≤ radius := by
    have hres := frozenResidualNormLogarithmicRadius_ge_half hS hlog
    dsimp only [radius]
    linarith [target.coefficientSum_nonneg]
  have hq : 0 < q := logarithmicTailTolerance_pos hn E
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by linarith
  have hlogPos : 0 < Real.log (n : ℝ) := by linarith
  have htolAnti {a b : ℝ} (hab : a ≤ b) :
      logarithmicTailTolerance n b ≤ logarithmicTailTolerance n a := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le hlogOne (by linarith)
  have hqOne' : q ≤ 1 := hqOne.le
  have hcal := radiusNormalizedCubicSmallBall_calibration_cube hradius hq hqOne'
  have hu : 0 < u := hcal.1
  have huR : 3 * u / 2 ≤ radius := hcal.2.1
  have hqCube : q ^ 3 = logarithmicTailTolerance n (3 * E) := by
    dsimp only [q]
    unfold logarithmicTailTolerance
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogPos.le]
    congr 1
    ring
  have hqTarget : logarithmicTailTolerance n (3 * E) ≤ qTarget :=
    htolAnti hCubicMargin
  have hcubic : radius ^ 2 * (3 * u / 2) ^ 3 ≤ qTarget := by
    calc
      radius ^ 2 * (3 * u / 2) ^ 3 ≤ q ^ 3 := hcal.2.2
      _ = logarithmicTailTolerance n (3 * E) := hqCube
      _ ≤ qTarget := hqTarget
  have hqRadius : qRadius ≤ qTarget := htolAnti hTargetMargin
  have hgRadius : g < ENNReal.ofReal qRadius := by
    simpa only [g, qRadius, floor, B, r,
      scheduledAdaptedChordGoodEnvironmentFailure] using hM
  have hg : g ≤ ENNReal.ofReal qTarget :=
    hgRadius.le.trans (ENNReal.ofReal_le_ofReal hqRadius)
  have hraw := measure_frozenReferenceCosineCompactifiedField_continuumSmallBall_le_canonical
    (n := n) (r := r) (M := M) (N := N) hn0 hN target hfloor hmesh
      hsigma hsigmaSq hB hS hlog hu huR
  have hCubicBound : C * radius ^ 2 * (3 * u / 2) ^ 3 ≤ C * qTarget := by
    calc
      C * radius ^ 2 * (3 * u / 2) ^ 3 =
          C * (radius ^ 2 * (3 * u / 2) ^ 3) := by ring
      _ ≤ C * qTarget := mul_le_mul_of_nonneg_left hcubic hC
  have hqRadius' : ENNReal.ofReal qRadius ≤ ENNReal.ofReal qTarget :=
    ENNReal.ofReal_le_ofReal hqRadius
  have hqTargetNonneg : 0 ≤ qTarget :=
    (logarithmicTailTolerance_pos hn (D + 1)).le
  have hCqTargetNonneg : 0 ≤ C * qTarget := mul_nonneg hC hqTargetNonneg
  have hfinal : ENNReal.ofReal ((5 + C) * qTarget) <
      ENNReal.ofReal (logarithmicTailTolerance n D) :=
    (ENNReal.ofReal_lt_ofReal_iff
      (logarithmicTailTolerance_pos hn D)).mpr
        (by simpa only [qTarget] using hscale)
  have hsum : (5 : ENNReal) * ENNReal.ofReal qTarget +
      ENNReal.ofReal (C * qTarget) = ENNReal.ofReal ((5 + C) * qTarget) := by
    rw [show (5 : ENNReal) = ENNReal.ofReal 5 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hqTargetNonneg)
        hCqTargetNonneg]
    congr 1
    ring
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [r] using hquarter
  · simpa only [r] using hwidth
  · constructor
    · exact hgRadius
    · have hfield := hraw
      have hbound :
          (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
            {z | ∃ p : CompactifiedChordEndpoint,
              ‖frozenReferenceCosineCompactifiedField n r M
                (nonAmplitudeEnvironmentTuple n r z) target
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
            g + (g + ENNReal.ofReal qRadius) +
              (g + (ENNReal.ofReal qRadius +
                ENNReal.ofReal (C * radius ^ 2 * (3 * u / 2) ^ 3))) := by
          simpa only [g, qRadius, C, radius, B, r, floor] using hfield
      calc
        _ ≤ g + (g + ENNReal.ofReal qRadius) +
            (g + (ENNReal.ofReal qRadius +
              ENNReal.ofReal (C * radius ^ 2 * (3 * u / 2) ^ 3))) := hbound
        _ ≤ ENNReal.ofReal qTarget + (ENNReal.ofReal qTarget + ENNReal.ofReal qTarget) +
            (ENNReal.ofReal qTarget +
              (ENNReal.ofReal qTarget + ENNReal.ofReal (C * qTarget))) := by
                gcongr
        _ = ENNReal.ofReal ((5 + C) * qTarget) := by
          calc
            _ = (5 : ENNReal) * ENNReal.ofReal qTarget +
                ENNReal.ofReal (C * qTarget) := by ring
            _ = _ := hsum
        _ < _ := hfinal

/-- One scheduled grid controls both the good-environment failure and the
radius-normalized reference-field small-ball event. -/
theorem
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank_quarterRank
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
  have hgeneric :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicExponent
      (R := R) (D := D + 1) (S := D + 3) (E := D + 2) hR
      (by linarith) (by linarith) (by nlinarith [hD]) target
  obtain ⟨N, delta, hN, hdelta, htail⟩ := hgeneric
  refine ⟨N, delta, hN, hdelta, ?_⟩
  filter_upwards [htail] with n htail
  obtain ⟨M, hquarter, hwidth, hgood, hfield⟩ := htail
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨hquarter, hwidth, ?_⟩
  constructor
  · simpa only [show D + 3 + 2 = D + 5 by ring] using hgood
  · simpa only [show D + 3 + 2 = D + 5 by ring] using hfield

/-- The cubic tail keeps the one-third loss in the Gaussian threshold while
using the same scheduled grid as the environment event. -/
theorem exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicScale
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
          let u := logarithmicTailTolerance n ((D + 1) / 3) / (8 * (1 + radius))
          scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B <
              ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) ∧
            (initializationProbabilitySpace n r :
                Measure (InitializationCoordinate n r → ℝ))
              {z | ∃ p : CompactifiedChordEndpoint,
                ‖frozenReferenceCosineCompactifiedField n r M
                  (nonAmplitudeEnvironmentTuple n r z) target
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} <
              ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hgeneric :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicExponent
      (R := R) (D := D) (S := D + 3) (E := (D + 1) / 3) hR hD
      (by linarith) (by nlinarith) target
  obtain ⟨N, delta, hN, hdelta, htail⟩ := hgeneric
  refine ⟨N, delta, hN, hdelta, ?_⟩
  filter_upwards [htail] with n htail
  obtain ⟨M, hquarter, hwidth, hgood, hfield⟩ := htail
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨hquarter, hwidth, ?_⟩
  constructor
  · simpa only [show D + 3 + 2 = D + 5 by ring] using hgood
  · simpa only [show D + 3 + 2 = D + 5 by ring] using hfield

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

#print axioms exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicExponent
#print axioms exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicScale
#print axioms
  exists_eventually_shared_scheduledEnvironment_referenceField_tail_logarithmicRank_quarterRank

end

end MMNNTrain
