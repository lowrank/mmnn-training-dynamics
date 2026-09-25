import MMNNTrain.InitializationAdaptiveComplementErrorThreeWaySplit
import MMNNTrain.InitializationRenewalScalePositiveStrictCutoffTail

/-!
# Source tail for the literal lower-cutoff complement at half renewal scale

The lower-cutoff complement in the adaptive three-way split is the existing
strict complement at half the positive renewal cutoff. The rank-effective
strict-complement Gaussian bound therefore controls its source norm without
paying an ambient `sqrt n` factor.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

/-- The lower-cutoff complement source norm has a power-small radius at the
actual half-renewal cutoff, with the same finite mesh and Markov charges as
the already proved full-renewal estimate. -/
theorem measure_initializationLowerCutoffComplementSourceTailEvent_halfRenewal
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hone : 1 ≤ (n : ℝ)) :
    let M := generalDeltaStrictTailDegree n r δ 1 (1 / (n : ℝ) ^ 20)
    let sigma := renewalScalePositiveStrictCutoff n r M / 2
    let radius := (n : ℝ) ^ (-(1 : ℝ) / 10)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (sourceActualCompressionLowerCutoffComplementVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)) := by
  dsimp only
  let t : ℝ := 1 / (n : ℝ) ^ 20
  let x : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 8)
  let y : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let M := generalDeltaStrictTailDegree n r δ 1 t
  let sigma := renewalScalePositiveStrictCutoff n r M / 2
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ht : 0 < t := by dsimp only [t]; positivity
  have hx : 0 < x := by dsimp only [x]; positivity
  have hy : 0 < y := by dsimp only [y]; positivity
  have htx : t ≤ x := by
    dsimp only [t, x]
    rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg hnreal.le]
    apply Real.rpow_le_rpow_of_exponent_le hone
    norm_num
  have hquot : x ^ 2 / y ^ 2 = (n : ℝ) ^ (-(1 : ℝ) / 20) := by
    dsimp only [x, y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnreal.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hnreal.le,
      ← Real.rpow_sub hnreal]
    congr 1
    ring
  have hmarkov : (1 / 3 : ℝ) * (t + x / 2) ^ 2 / y ^ 2 ≤
      (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) := by
    have hsmall : t + x / 2 ≤ 2 * x := by linarith
    have hsq : (t + x / 2) ^ 2 ≤ (2 * x) ^ 2 := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mpr hsmall
    calc
      (1 / 3 : ℝ) * (t + x / 2) ^ 2 / y ^ 2 ≤
          (1 / 3 : ℝ) * (2 * x) ^ 2 / y ^ 2 := by gcongr
      _ = (4 / 3 : ℝ) * (x ^ 2 / y ^ 2) := by ring
      _ = (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) := by rw [hquot]
  have hsigma : 0 ≤ sigma := by
    dsimp only [sigma]
    exact div_nonneg (renewalScalePositiveStrictCutoff_pos n r M hn).le (by norm_num)
  have hscale : sigma *
      Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) = x / 2 := by
    dsimp only [sigma]
    rw [div_mul_eq_mul_div, renewalScalePositiveStrictCutoff_mul_sqrt]
  have hraw := generalDelta_logDegree_strictComplement_globalMarkovTail
    (δ := δ) (D := (1 : ℝ)) (tolerance := t) (tau := sigma) (radius := y)
      n r hn hr hδ hδone (by norm_num : (0 : ℝ) < 1) ht hsigma hy
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r M sigma y) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (t + sigma * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)) ^ 2 / y ^ 2) at hraw
  rw [hscale] at hraw
  have hevent : {z : InitializationCoordinate n r → ℝ |
      y ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (sourceActualCompressionLowerCutoffComplementVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} =
      initializationActualStrictComplementSourceTailEvent n r M sigma y := by
    ext z
    simp only [initializationActualStrictComplementSourceTailEvent,
      sourceActualCompressionLowerCutoffComplementVector_sq_eq_strictComplement,
      initializationActualStrictComplement]
    rfl
  rw [hevent]
  exact hraw.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hmarkov))

/-- The literal lower-cutoff complement source norm has an inverse-logarithmic
tail at half the positive renewal cutoff. -/
theorem eventually_measure_initializationLowerCutoffComplementSourceTailEvent_halfRenewal
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)
      let sigma := renewalScalePositiveStrictCutoff n r M / 2
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | (n : ℝ) ^ (-(1 : ℝ) / 10) ≤
          ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (sourceActualCompressionLowerCutoffComplementVector (M := M)
              (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  have hrankPos :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  have hmarkov := eventually_renewalScaleCutoffMarkovCharge_le_half_logTail D
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    4 (D + 4) (by norm_num)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 1, hrankPos, hqOne, hmarkov, hscale, hlog] with
    n hn hrankPos hqOne hmarkov hscale hlog
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let p := (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpbound : p ≤ logarithmicTailTolerance n D / 2 := by
    simpa only [p] using hmarkov
  have hqbound : 2 * q ≤ logarithmicTailTolerance n D / 2 := by
    have hmiddle : logarithmicTailTolerance n (D + 4) ≤
        logarithmicTailTolerance n D :=
      logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
    have hstep : 4 * q ≤ logarithmicTailTolerance n (D + 4) := by
      simpa only [q, show D + 4 + 1 = D + 5 by ring] using hscale.le
    linarith
  have htail := measure_initializationLowerCutoffComplementSourceTailEvent_halfRenewal
    n r (by omega) (by dsimp only [r]; omega) hq hqOne.le
      (by exact_mod_cast (show 1 ≤ n by omega))
  dsimp only at htail ⊢
  calc
    _ ≤ ENNReal.ofReal (2 * q) + ENNReal.ofReal p := by simpa only [r, q, p] using htail
    _ = ENNReal.ofReal (2 * q + p) := by rw [ENNReal.ofReal_add (by positivity) hp]
    _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) :=
      ENNReal.ofReal_le_ofReal (by linarith)

#print axioms measure_initializationLowerCutoffComplementSourceTailEvent_halfRenewal
#print axioms eventually_measure_initializationLowerCutoffComplementSourceTailEvent_halfRenewal

end

end MMNNTrain
