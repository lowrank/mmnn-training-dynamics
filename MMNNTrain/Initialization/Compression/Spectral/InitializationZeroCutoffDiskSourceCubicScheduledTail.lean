import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffDiskFullEntryThreshold
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskZeroCutoffComplementTail
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule

/-!
# Cubic source-amplitude tail at the canonical disk threshold

The disk outer-weight cutoff is eventually width-sized, so the existing
cubic Hilbert-source estimate applies on the logarithmic-rank schedule.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

/-- The calibrated disk outer-weight cutoff is eventually no larger than the width. -/
theorem eventually_diskOuterThreshold_le_width
    {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r (q / 4) ≤ (n : ℝ) := by
  have hquantile := eventually_sharedGaussianQuantiles_le_width
    (R := R) (D := D + 6) (by linarith)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    4 (D + 5) (by norm_num)
  have hrank := (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [hquantile, hscale, hrank, eventually_gt_atTop (1 : ℕ)]
    with n hquantile hscale hrank hn
  dsimp only at hquantile ⊢
  let r := logarithmicHiddenRank R n
  let q5 := logarithmicTailTolerance n (D + 5)
  let q6 := logarithmicTailTolerance n (D + 6)
  have hq5 : 0 < q5 := logarithmicTailTolerance_pos hn (D + 5)
  have hq6 : 0 < q6 := logarithmicTailTolerance_pos hn (D + 6)
  have hs : 4 * q6 ≤ q5 := by
    simpa only [q5, q6, show D + 5 + 1 = D + 6 by ring] using hscale.le
  have hr : 0 < (r : ℝ) := by exact_mod_cast hrank
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcount : 4 * (n : ℝ) * (r : ℝ) ≤
      2 * (fullEntryGaussianCoordinateCount n r : ℝ) := by
    unfold fullEntryGaussianCoordinateCount
    push_cast
    nlinarith
  have hratio : 4 * (n : ℝ) * (r : ℝ) / (q5 / 4) ≤
      2 * (fullEntryGaussianCoordinateCount n r : ℝ) / q6 := by
    have hcross : 16 * (n : ℝ) * (r : ℝ) * q6 ≤
        2 * (fullEntryGaussianCoordinateCount n r : ℝ) * q5 := by
      have hleft := mul_le_mul_of_nonneg_left hs
        (by positivity : 0 ≤ 4 * (n : ℝ) * (r : ℝ))
      have hright := mul_le_mul_of_nonneg_right hcount hq5.le
      nlinarith
    apply (div_le_div_iff₀ (by positivity : 0 < q5 / 4) hq6).2
    nlinarith [hcross]
  have hratioPos : 0 < 4 * (n : ℝ) * (r : ℝ) / (q5 / 4) := by positivity
  have hvariance : 0 ≤ (outerWeightVariance r : ℝ) := by positivity
  calc
    initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r (q5 / 4) ≤ fullEntryGaussianOuterThreshold n r q6 := by
      unfold initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        fullEntryGaussianOuterThreshold
      exact Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (Real.log_le_log hratioPos hratio)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hvariance))
    _ ≤ (n : ℝ) := hquantile.2

/-- The literal full-source cubic Hilbert tail at the disk cutoff costs the
shared Gaussian allocation plus the existing `n⁻²` source charge. -/
theorem eventually_measureReal_sourceInitialAmplitudeL2HilbertTail_disk_cubic_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r ((n : ℝ) ^ 3)) ≤
        q + 1 / (n : ℝ) ^ 2 := by
  have hentry := eventually_measureReal_fullEntryEvent_diskOuter_compl_le_logTail hR hD
  have hW := eventually_diskOuterThreshold_le_width (R := R)
    (by linarith) hD
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  filter_upwards [hentry, hW, hrank, eventually_gt_atTop (1 : ℕ)]
    with n hentry hW hrank hn
  dsimp only at hentry hW ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r (q / 4)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hWnonneg : 0 ≤ W := Real.sqrt_nonneg _
  have hentryENN : μ (fullEntryEvent n r B B W B)ᶜ ≤ ENNReal.ofReal q := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hentry
  have htail := measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_cubic_le
    n r (by omega) (Nat.ne_of_gt (by omega : 0 < n)) B B W B
    hWnonneg hW hrank hentryENN
  have htailFinite : μ (initializationSourceInitialAmplitudeL2HilbertTailEvent
      n r ((n : ℝ) ^ 3)) ≠ ∞ := measure_ne_top _ _
  have hqFinite : ENNReal.ofReal q + ENNReal.ofReal (1 / (n : ℝ) ^ 2) ≠ ∞ :=
    (ENNReal.add_ne_top).2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hqnonneg : 0 ≤ q :=
    (logarithmicTailTolerance_pos hn (D + 5)).le
  have hn2nonneg : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  change μ.real (initializationSourceInitialAmplitudeL2HilbertTailEvent
    n r ((n : ℝ) ^ 3)) ≤ q + 1 / (n : ℝ) ^ 2
  change μ (initializationSourceInitialAmplitudeL2HilbertTailEvent
    n r ((n : ℝ) ^ 3)) ≤ ENNReal.ofReal q + ENNReal.ofReal (1 / (n : ℝ) ^ 2) at htail
  change (μ (initializationSourceInitialAmplitudeL2HilbertTailEvent
    n r ((n : ℝ) ^ 3))).toReal ≤ _
  calc
    (μ (initializationSourceInitialAmplitudeL2HilbertTailEvent
      n r ((n : ℝ) ^ 3))).toReal ≤
        (ENNReal.ofReal q + ENNReal.ofReal (1 / (n : ℝ) ^ 2)).toReal :=
      (ENNReal.toReal_le_toReal htailFinite hqFinite).2 htail
    _ = q + 1 / (n : ℝ) ^ 2 := by
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hqnonneg, ENNReal.toReal_ofReal hn2nonneg]

#print axioms eventually_measureReal_sourceInitialAmplitudeL2HilbertTail_disk_cubic_le

end

end MMNNTrain
