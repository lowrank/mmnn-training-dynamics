import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandHilbertSchmidtRadiusScale
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedHighRadiusCap
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedProjectionErrorScale

/-!
# Canonical outer-row cap for the cutoff-band Hilbert--Schmidt radius

The calibrated disk-event outer threshold is dominated by an existing
full-entry Gaussian outer threshold after spending one additional logarithm
of the failure allocation. The existing rank-weighted full-entry quantile
bound then controls the row `ℓ¹` radius without a new Gaussian estimate.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- A full-entry outer Gaussian threshold with one quarter of the disk
allocation dominates the disk-event outer threshold. -/
theorem complexDiskOuterWeightThreshold_le_fullEntryOuterThreshold
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {delta epsilon : ℝ} (hdelta : 0 < delta) (hepsilon : 0 < epsilon)
    (hepsilonSmall : epsilon ≤ delta / 4) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
      n r delta ≤ fullEntryGaussianOuterThreshold n r epsilon := by
  let count := fullEntryGaussianCoordinateCount n r
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrreal : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hcount : (n : ℝ) * (r : ℝ) ≤ 2 * (count : ℝ) := by
    dsimp only [count, fullEntryGaussianCoordinateCount]
    push_cast
    nlinarith [mul_nonneg hnreal.le hrreal.le]
  have hratio : 4 * (n : ℝ) * (r : ℝ) / delta ≤
      2 * (count : ℝ) / epsilon := by
    have hsmall : 4 * (n : ℝ) * (r : ℝ) / delta ≤
        (n : ℝ) * (r : ℝ) / epsilon := by
      apply (div_le_div_iff₀ hdelta hepsilon).mpr
      nlinarith [mul_nonneg (mul_nonneg hnreal.le hrreal.le)
        (sub_nonneg.mpr hepsilonSmall)]
    exact hsmall.trans (div_le_div_of_nonneg_right hcount hepsilon.le)
  have hratioPos : 0 < 4 * (n : ℝ) * (r : ℝ) / delta := by positivity
  have hlog := Real.log_le_log hratioPos hratio
  unfold initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    fullEntryGaussianOuterThreshold
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hlog (by positivity))

/-- The literal maximum-entry outer threshold, multiplied by the hidden
rank to form a row `ℓ¹` radius, is eventually below the fortieth-power
scale used by the cutoff-band Hilbert--Schmidt estimate. -/
theorem eventually_positiveFineComplexDiskOuterRowRadius_le_fortiethPower
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let delta := logarithmicTailTolerance n (D + 5) / 4
      (r : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
          n r delta ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
  have hrank := eventually_logarithmicHiddenRank_cast_le_fortiethPower R
  have hrankPos := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  have houter := eventually_scheduledOuterGaussianScale_le_subpower
    R (D + 1) (1 / 40) (by linarith) (by linarith) (by norm_num)
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hrank, hrankPos, houter,
    hlogAtTop.eventually (eventually_ge_atTop 16), eventually_ge_atTop 2] with
    n hrank hrankPos houter hlog hn
  dsimp only at houter ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let epsilon := logarithmicTailTolerance n (D + 6)
  let delta := q / 4
  let ell := Real.log (n : ℝ)
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  let Wfull := fullEntryGaussianOuterThreshold n r epsilon
  let x := (n : ℝ) ^ ((1 : ℝ) / 40)
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r] at *; omega
  have hell : 0 < ell := by dsimp only [ell]; linarith
  have hq : 0 < q := logarithmicTailTolerance_pos (by omega : 1 < n) (D + 5)
  have hepsilon : 0 < epsilon :=
    logarithmicTailTolerance_pos (by omega : 1 < n) (D + 6)
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have heq : epsilon = q / ell := by
    calc
      epsilon = ell ^ (-(D + 5) - 1) := by
        dsimp only [epsilon, ell, logarithmicTailTolerance]
        congr 1
        ring
      _ = ell ^ (-(D + 5)) / ell ^ (1 : ℝ) := Real.rpow_sub hell _ _
      _ = q / ell := by
        dsimp only [q, ell, logarithmicTailTolerance]
        rw [Real.rpow_one]
  have hepsilonSmall : epsilon ≤ delta / 4 := by
    rw [heq]
    have hdiv : q / ell ≤ q / 16 := by
      apply (div_le_div_iff₀ hell (by norm_num : (0 : ℝ) < 16)).mpr
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr (by
        linarith : 0 ≤ ell - 16))]
    dsimp only [delta]
    convert hdiv using 1
    ring
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hWfull : 0 ≤ Wfull := Real.sqrt_nonneg _
  have hcompare : W ≤ Wfull :=
    complexDiskOuterWeightThreshold_le_fullEntryOuterThreshold
      n r hn0 hr0 hdelta hepsilon hepsilonSmall
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hrank' : (r : ℝ) ≤ x := by simpa only [r, x] using hrank
  have hscale : 1 + (r : ℝ) * Wfull ^ 2 ≤ x := by
    simpa only [r, epsilon, Wfull, x, show D + 1 + 5 = D + 6 by ring] using houter
  have hscaled : (r : ℝ) * W ^ 2 ≤ x := by
    have hsq : W ^ 2 ≤ Wfull ^ 2 :=
      (sq_le_sq₀ hW hWfull).mpr hcompare
    calc
      (r : ℝ) * W ^ 2 ≤ (r : ℝ) * Wfull ^ 2 := by gcongr
      _ ≤ x := by linarith
  have hsq : ((r : ℝ) * W) ^ 2 ≤ x ^ 2 := by
    calc
      ((r : ℝ) * W) ^ 2 = (r : ℝ) * ((r : ℝ) * W ^ 2) := by ring
      _ ≤ x * x := by gcongr
      _ = x ^ 2 := by ring
  have hrow : (r : ℝ) * W ≤ x := by
    nlinarith [mul_nonneg (Nat.cast_nonneg r) hW]
  simpa only [r, delta, q, W, x] using hrow

#print axioms complexDiskOuterWeightThreshold_le_fullEntryOuterThreshold
#print axioms eventually_positiveFineComplexDiskOuterRowRadius_le_fortiethPower

end

end MMNNTrain
