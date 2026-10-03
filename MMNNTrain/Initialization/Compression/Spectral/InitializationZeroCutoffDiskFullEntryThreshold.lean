import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffActualMapCanonicalRawLedger
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank

/-!
# The calibrated disk outer threshold covers full entry

The disk event allocates a quarter of the shared Gaussian tolerance, so its
outer-weight threshold exceeds the full-entry shared-quantile threshold.
This lets the existing full-entry probability budget be reused unchanged.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- With a quarter of the common failure tolerance, the disk-event maximum
outer-weight threshold dominates the full-entry outer quantile. -/
theorem fullEntryGaussianOuterThreshold_le_complexDiskOuterThreshold_quarter
    (n r : ℕ) (hn : 0 < n) (hr : 0 < r) {q : ℝ} (hq : 0 < q) :
    fullEntryGaussianOuterThreshold n r q ≤
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r (q / 4) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hnnonneg : (0 : ℝ) ≤ n := by positivity
  have hrnonneg : (0 : ℝ) ≤ r := by positivity
  have hnle : (n : ℝ) ≤ (n : ℝ) * (r : ℝ) := by
    nlinarith [mul_nonneg hnnonneg (show (0 : ℝ) ≤ r - 1 by linarith)]
  have hrle : (r : ℝ) ≤ (n : ℝ) * (r : ℝ) := by
    nlinarith [mul_nonneg hrnonneg (show (0 : ℝ) ≤ n - 1 by linarith)]
  have hone : (1 : ℝ) ≤ (n : ℝ) * (r : ℝ) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith)
      (show (0 : ℝ) ≤ r - 1 by linarith)]
  have hcount : (fullEntryGaussianCoordinateCount n r : ℝ) ≤
      8 * (n : ℝ) * (r : ℝ) := by
    unfold fullEntryGaussianCoordinateCount
    push_cast
    nlinarith
  have hratio : 2 * (fullEntryGaussianCoordinateCount n r : ℝ) / q ≤
      4 * (n : ℝ) * (r : ℝ) / (q / 4) := by
    have hnum : 2 * (fullEntryGaussianCoordinateCount n r : ℝ) ≤
        16 * (n : ℝ) * (r : ℝ) := by nlinarith
    calc
      2 * (fullEntryGaussianCoordinateCount n r : ℝ) / q ≤
          (16 * (n : ℝ) * (r : ℝ)) / q :=
        div_le_div_of_nonneg_right hnum hq.le
      _ = 4 * (n : ℝ) * (r : ℝ) / (q / 4) := by field_simp; ring
  have hratioPos : 0 < 2 * (fullEntryGaussianCoordinateCount n r : ℝ) / q := by
    unfold fullEntryGaussianCoordinateCount
    positivity
  have hvariance : 0 ≤ (outerWeightVariance r : ℝ) := by positivity
  unfold fullEntryGaussianOuterThreshold
    initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (Real.log_le_log hratioPos hratio)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hvariance))

/-- Increasing only the outer-weight threshold decreases the charged finite
Gaussian full-entry budget. -/
theorem fullEntryGaussianFailureBudget_mono_outer
    (n r : ℕ) (B A H W₁ W₂ : ℝ) (hr : 0 < r)
    (hW₁ : 0 ≤ W₁) (hW : W₁ ≤ W₂) :
    fullEntryGaussianFailureBudget n r B A W₂ H ≤
      fullEntryGaussianFailureBudget n r B A W₁ H := by
  have hvariance : 0 < (outerWeightVariance r : ℝ) := by
    rw [outerWeightVariance_coe]
    positivity
  have hsq : W₁ ^ 2 ≤ W₂ ^ 2 := (sq_le_sq₀ hW₁ (hW₁.trans hW)).mpr hW
  have htail : 2 * Real.exp (-W₂ ^ 2 / (2 * (outerWeightVariance r : ℝ))) ≤
      2 * Real.exp (-W₁ ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold fullEntryGaussianFailureBudget
  gcongr

/-- At logarithmic rank, the full-entry budget with the disk outer threshold
is no larger than the shared inverse-log Gaussian allocation. -/
theorem eventually_fullEntryGaussianFailureBudget_diskOuter_le_logTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta
      fullEntryGaussianFailureBudget n r B B W B ≤ q := by
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (show 0 < R by linarith) (show 0 < D + 5 by linarith)
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  filter_upwards [hfull, hrank, eventually_gt_atTop 1] with n hfull hrank hn
  dsimp only at hfull ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let Wfull := fullEntryGaussianOuterThreshold n r q
  let Wdisk := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r (q / 4)
  have hn0 : 0 < n := by omega
  have hr0 : 0 < r := by dsimp only [r]; omega
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hWfull : 0 ≤ Wfull := Real.sqrt_nonneg _
  have hcompare : Wfull ≤ Wdisk :=
    fullEntryGaussianOuterThreshold_le_complexDiskOuterThreshold_quarter n r hn0 hr0 hq
  exact (fullEntryGaussianFailureBudget_mono_outer n r B B B Wfull Wdisk
    hr0 hWfull hcompare).trans hfull

/-- The literal full-entry failure used by the canonical zero-cutoff map
ledger spends at most one copy of the shared inverse-log tolerance. -/
theorem eventually_measureReal_fullEntryEvent_diskOuter_compl_le_logTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (fullEntryEvent n r B B W B)ᶜ ≤ q := by
  have hbudget := eventually_fullEntryGaussianFailureBudget_diskOuter_le_logTail hR hD
  filter_upwards [hbudget] with n hbudget
  dsimp only at hbudget ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r (q / 4)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hgood : 1 - fullEntryGaussianFailureBudget n r B B W B ≤
      μ.real (fullEntryEvent n r B B W B) := by
    simpa only [μ] using initialization_fullEntry_measure_lower_bound_calibrated
      n r hB hB hW hB
  have hsum : μ.real (fullEntryEvent n r B B W B) +
      μ.real (fullEntryEvent n r B B W B)ᶜ = 1 :=
    probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B B W B)
  change μ.real (fullEntryEvent n r B B W B)ᶜ ≤ q
  linarith

#print axioms fullEntryGaussianOuterThreshold_le_complexDiskOuterThreshold_quarter
#print axioms fullEntryGaussianFailureBudget_mono_outer
#print axioms eventually_fullEntryGaussianFailureBudget_diskOuter_le_logTail
#print axioms eventually_measureReal_fullEntryEvent_diskOuter_compl_le_logTail

end

end MMNNTrain
