import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank

/-!
# Shared Gaussian quantiles for the adapted grid event

The finite full-entry budget already uses shared Gaussian quantiles. The
grid-event theorem additionally needs their nonnegativity and a centered
amplitude threshold. Those are consequences of the same quantile definition.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- The trainable shared quantile satisfies the centered-amplitude condition
required by the actual-section determinant estimate. -/
theorem fullEntryGaussianTrainableThreshold_center
    {n r : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 1) :
    1 ≤ ((n : ℝ) + 1) * fullEntryGaussianTrainableThreshold n r δ := by
  let count := fullEntryGaussianCoordinateCount n r
  let x : ℝ := (n : ℝ)
  let logRatio : ℝ := Real.log (2 * (count : ℝ) / δ)
  let rad : ℝ := 2 * (trainableVariance n : ℝ) * logRatio
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hxpos : 0 < x := by linarith
  have hcount : (1 : ℝ) ≤ count := by
    change (1 : ℝ) ≤ ((2 + n + n * r + r + r * n : ℕ) : ℝ)
    exact_mod_cast (by omega : 1 ≤ 2 + n + n * r + r + r * n)
  have hratio : (2 : ℝ) ≤ 2 * (count : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have hlog : (1 / 2 : ℝ) ≤ logRatio := by
    have hmonotone := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hratio
    dsimp only [logRatio]
    nlinarith [Real.log_two_gt_d9]
  have hrad : 0 ≤ rad := by
    dsimp only [rad]
    positivity
  have hradLower : 1 / (3 * x) ≤ rad := by
    dsimp only [rad, x]
    rw [trainableVariance_coe]
    have hscale : 0 ≤ 2 * (1 / (3 * (n : ℝ))) := by positivity
    calc
      1 / (3 * (n : ℝ)) = 2 * (1 / (3 * (n : ℝ))) * (1 / 2) := by ring
      _ ≤ 2 * (1 / (3 * (n : ℝ))) * logRatio :=
        mul_le_mul_of_nonneg_left hlog hscale
  have hpoly : 3 * x ≤ (x + 1) ^ 2 := by
    nlinarith [mul_nonneg hxpos.le (show 0 ≤ x - 1 by linarith)]
  have hbase : 1 ≤ (x + 1) ^ 2 * (1 / (3 * x)) := by
    calc
      1 ≤ (x + 1) ^ 2 / (3 * x) :=
        (le_div_iff₀ (by positivity : 0 < 3 * x)).mpr (by simpa only [one_mul] using hpoly)
      _ = (x + 1) ^ 2 * (1 / (3 * x)) := by ring
  have hradProduct : 1 ≤ (x + 1) ^ 2 * rad :=
    hbase.trans (mul_le_mul_of_nonneg_left hradLower (by positivity))
  have hsqrt : (Real.sqrt rad) ^ 2 = rad := Real.sq_sqrt hrad
  have hsqrtNonneg : 0 ≤ Real.sqrt rad := Real.sqrt_nonneg _
  have hsquare : 1 ≤ ((x + 1) * Real.sqrt rad) ^ 2 := by
    rw [mul_pow, hsqrt]
    exact hradProduct
  have hnonneg : 0 ≤ (x + 1) * Real.sqrt rad := by positivity
  change 1 ≤ (x + 1) * Real.sqrt rad
  nlinarith

/-- Eventually, both shared quantiles and the centered-amplitude condition
meet all elementary scalar requirements of the grid-event tail theorem. -/
theorem eventually_sharedGaussianQuantiles_adaptedGrid_admissible
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n D
      0 < n ∧ 0 < r ∧ 0 < q ∧ q ≤ 1 ∧
        0 ≤ fullEntryGaussianTrainableThreshold n r q ∧
        0 ≤ fullEntryGaussianOuterThreshold n r q ∧
        1 ≤ ((n : ℝ) + 1) * fullEntryGaussianTrainableThreshold n r q := by
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  have hqSmall : ∀ᶠ n : ℕ in atTop, logarithmicTailTolerance n D < 1 :=
    eventually_logarithmicTailTolerance_lt hD zero_lt_one
  filter_upwards [eventually_gt_atTop 1, hrank, hqSmall] with n hn hrank hqSmall
  dsimp only
  have hq : 0 < logarithmicTailTolerance n D := logarithmicTailTolerance_pos hn D
  exact ⟨Nat.zero_lt_of_lt hn, Nat.lt_of_lt_of_le Nat.zero_lt_one hrank,
    hq, hqSmall.le, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    fullEntryGaussianTrainableThreshold_center (Nat.le_of_lt hn) hq hqSmall.le⟩

end

end MMNNTrain
