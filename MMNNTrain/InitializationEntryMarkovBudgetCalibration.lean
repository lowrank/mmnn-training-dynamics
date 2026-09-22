import MMNNTrain.InitializationSmallBallBudgetCalibration
import MMNNTrain.InitializationSourceOutputMarkovTailRate

/-!
An explicit width-aware calibration for the entry-side Markov term.  The
radius is chosen from the actual numerator, so polynomial width/rank growth
is not silently treated as logarithmic decay.
-/

namespace MMNNTrain

noncomputable section

/-- Radius that spends `q / 16` on the entry-side source-output Markov term. -/
noncomputable def initializationEntryMarkovRadiusSharedQuantile
    (n r : ℕ) (W q : ℝ) : ℝ :=
  Real.sqrt (((1 / 3 : ℝ) * (1 + (r : ℝ) * W ^ 2) * (n : ℝ)) / (q / 16))

/-- The logarithmic exponent that makes the source-output radius dominate the
width-aware entry radius.  The `+1` already present in
`sourceOutputMarkovRadius` supplies harmless slack. -/
noncomputable def initializationEntrySourceExponent
    (n r : ℕ) (W q : ℝ) : ℝ :=
  max 0 (Real.log (initializationEntryMarkovRadiusSharedQuantile n r W q) /
    Real.log (Real.log (n : ℝ)))

/-- The constructive exponent choice dominates the width-aware entry radius. -/
theorem initializationEntryMarkovRadius_le_sourceOutputMarkovRadius_of_exponent
    {n r : ℕ} {W q : ℝ} (hn : n ≠ 0) (hq : 0 < q)
    (hlog : 1 < Real.log (n : ℝ)) :
    initializationEntryMarkovRadiusSharedQuantile n r W q ≤
      sourceOutputMarkovRadius n (initializationEntrySourceExponent n r W q) := by
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_ne_zero hn
  have hradius_pos : 0 < initializationEntryMarkovRadiusSharedQuantile n r W q := by
    unfold initializationEntryMarkovRadiusSharedQuantile
    positivity
  have hu_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog
  have hlogu_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog
  have hquot : Real.log (initializationEntryMarkovRadiusSharedQuantile n r W q) ≤
      max 0 (Real.log (initializationEntryMarkovRadiusSharedQuantile n r W q) /
        Real.log (Real.log (n : ℝ))) * Real.log (Real.log (n : ℝ)) := by
    apply (div_le_iff₀ hlogu_pos).mp
    exact le_max_right _ _
  have hlog_bound : Real.log (initializationEntryMarkovRadiusSharedQuantile n r W q) ≤
      (max 0 (Real.log (initializationEntryMarkovRadiusSharedQuantile n r W q) /
        Real.log (Real.log (n : ℝ))) + 1) * Real.log (Real.log (n : ℝ)) := by
    nlinarith [hlogu_pos.le]
  simpa only [sourceOutputMarkovRadius, initializationEntrySourceExponent] using
    (Real.le_rpow_of_log_le hu_pos hlog_bound)

/-- The same exponent also spends at most `q / 8` on the source-output tail
once the width is beyond the explicit scalar threshold `12 / q`. -/
theorem logarithmicTailTolerance_entrySourceExponent_le_q_div_eight
    {n r : ℕ} {W q : ℝ} (hn : n ≠ 0) (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hlog : 1 < Real.log (n : ℝ)) (hn_large : 12 / q ≤ (n : ℝ)) :
    logarithmicTailTolerance n (initializationEntrySourceExponent n r W q) ≤ q / 8 := by
  let R := initializationEntryMarkovRadiusSharedQuantile n r W q
  let u := Real.log (n : ℝ)
  let D := initializationEntrySourceExponent n r W q
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_ne_zero hn
  have hu_pos : 0 < u := by
    dsimp only [u]
    exact zero_lt_one.trans hlog
  have hlogu_pos : 0 < Real.log u := by
    dsimp only [u]
    exact Real.log_pos hlog
  have hR_pos : 0 < R := by
    dsimp only [R]
    unfold initializationEntryMarkovRadiusSharedQuantile
    positivity
  have hR_sq : R ^ 2 =
      ((1 / 3 : ℝ) * (1 + (r : ℝ) * W ^ 2) * (n : ℝ)) / (q / 16) := by
    dsimp only [R]
    unfold initializationEntryMarkovRadiusSharedQuantile
    rw [Real.sq_sqrt]
    positivity
  have hR_large : 8 / q ≤ R := by
    have hfactor : (1 : ℝ) ≤ 1 + (r : ℝ) * W ^ 2 := by
      have hr_nonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
      have hterm : 0 ≤ (r : ℝ) * W ^ 2 := mul_nonneg hr_nonneg (sq_nonneg W)
      nlinarith
    have hR_sq_large : (8 / q) ^ 2 ≤ R ^ 2 := by
      rw [hR_sq]
      have hq16 : 0 < q / 16 := by positivity
      have hqn : 12 ≤ q * (n : ℝ) := by
        have h := (div_le_iff₀ hq).mp hn_large
        nlinarith
      have hfactor_prod : q * (n : ℝ) ≤
          (1 + (r : ℝ) * W ^ 2) * (q * (n : ℝ)) := by
        have hqn_nonneg : 0 ≤ q * (n : ℝ) := mul_nonneg hq.le hn_pos.le
        have hfactor_sub : 0 ≤ (1 + (r : ℝ) * W ^ 2) - 1 := by
          nlinarith [hfactor]
        nlinarith [mul_nonneg hqn_nonneg hfactor_sub]
      have hprod : 12 ≤ (1 + (r : ℝ) * W ^ 2) * (q * (n : ℝ)) :=
        hqn.trans hfactor_prod
      field_simp [ne_of_gt hq, ne_of_gt hq16]
      nlinarith [hprod]
    nlinarith [hR_pos]
  have hR_one : 1 < R := by
    have : 8 ≤ 8 / q := (le_div_iff₀ hq).2 (by nlinarith [hq_le_one])
    exact lt_of_lt_of_le (by norm_num) (this.trans hR_large)
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR_one
  have hD_nonneg : 0 ≤ D := by
    dsimp only [D, initializationEntrySourceExponent]
    exact le_max_left _ _
  have hR_le_pow : R ≤ u ^ D := by
    apply Real.le_rpow_of_log_le hu_pos
    have hquot : Real.log R / Real.log u ≤ D := by
      dsimp only [D, initializationEntrySourceExponent]
      exact le_max_right _ _
    exact (div_le_iff₀ hlogu_pos).mp hquot
  have hinv : 1 / u ^ D ≤ 1 / R := by
    exact one_div_le_one_div_of_le hR_pos hR_le_pow
  have htail : u ^ (-D) ≤ 1 / R := by
    simpa only [Real.rpow_neg hu_pos.le, one_div] using hinv
  have hR_q : 1 / R ≤ q / 8 := by
    apply (div_le_iff₀ hR_pos).2
    have hR_large' : 8 ≤ R * q := (div_le_iff₀ hq).mp hR_large
    nlinarith [hR_large']
  dsimp only [logarithmicTailTolerance, u, D] at htail ⊢
  exact htail.trans hR_q

/-- The width-aware entry-side Markov charge is exactly `q / 16` at the
shared radius. -/
theorem initializationEntryMarkovFailureBudget_eq_q_div_sixteen
    {n r : ℕ} {W q : ℝ} (hn : n ≠ 0) (hq : 0 < q) :
    (1 / 3 : ℝ) *
        (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
      initializationEntryMarkovRadiusSharedQuantile n r W q ^ 2 = q / 16 := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_ne_zero hn)
  have hnum : 0 < (1 / 3 : ℝ) * (1 + (r : ℝ) * W ^ 2) * (n : ℝ) := by
    positivity
  have hq16 : 0 < q / 16 := by positivity
  have hrad_sq : initializationEntryMarkovRadiusSharedQuantile n r W q ^ 2 =
      ((1 / 3 : ℝ) * (1 + (r : ℝ) * W ^ 2) * (n : ℝ)) / (q / 16) := by
    unfold initializationEntryMarkovRadiusSharedQuantile
    exact Real.sq_sqrt (div_nonneg hnum.le hq16.le)
  have hsqrt_n : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt hn_pos.le
  have hsqrt_factor : (Real.sqrt (1 + (r : ℝ) * W ^ 2)) ^ 2 =
      1 + (r : ℝ) * W ^ 2 := by
    apply Real.sq_sqrt
    positivity
  rw [hrad_sq]
  rw [show (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 =
      (1 + (r : ℝ) * W ^ 2) * (n : ℝ) by
        rw [mul_pow, hsqrt_factor, hsqrt_n]]
  field_simp [ne_of_gt hnum, ne_of_gt hq16]

/-- The full-entry Gaussian charge and the width-aware entry Markov charge
jointly fit the `q / 8` entry component budget. -/
theorem initializationEntryComponent_le_q_div_eight_of_sharedQuantiles
    {n r : ℕ} {W q : ℝ} (hn : n ≠ 0) (hr : r ≠ 0)
    (hq : 0 < q) (hq_le_one : q ≤ 1) :
    fullEntryGaussianFailureBudget n r
        (fullEntryGaussianTrainableThreshold n r (q / 16))
        (fullEntryGaussianTrainableThreshold n r (q / 16))
        (fullEntryGaussianOuterThreshold n r (q / 16))
        (fullEntryGaussianTrainableThreshold n r (q / 16)) +
      (1 / 3 : ℝ) *
          (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
        initializationEntryMarkovRadiusSharedQuantile n r W q ^ 2 ≤ q / 8 := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_ne_zero hn)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
  have hcount : (2 : ℝ) ≤ (fullEntryGaussianCoordinateCount n r : ℝ) := by
    norm_num [fullEntryGaussianCoordinateCount]
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hnr : 0 ≤ (n : ℝ) * (r : ℝ) := mul_nonneg hn0 hr0
    nlinarith
  have hbudget : q / 16 ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ) := by
    nlinarith
  have hfull := fullEntryGaussianFailureBudget_le_sharedQuantile
    n r hn hr (by positivity) hbudget
  have hmark := initializationEntryMarkovFailureBudget_eq_q_div_sixteen
    (n := n) (r := r) (W := W) (q := q) hn hq
  calc
    fullEntryGaussianFailureBudget n r
          (fullEntryGaussianTrainableThreshold n r (q / 16))
          (fullEntryGaussianTrainableThreshold n r (q / 16))
          (fullEntryGaussianOuterThreshold n r (q / 16))
          (fullEntryGaussianTrainableThreshold n r (q / 16)) +
        (1 / 3 : ℝ) *
            (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
          initializationEntryMarkovRadiusSharedQuantile n r W q ^ 2 ≤
        q / 16 + q / 16 := add_le_add hfull hmark.le
    _ = q / 8 := by ring

/-- The same entry allocation remains valid when the actual source radius is
larger than the width-aware shared radius.  This is the monotonicity bridge
needed by the synchronized canonical charge. -/
theorem initializationEntryComponent_le_q_div_eight_of_sharedQuantiles_of_largerRadius
    {n r : ℕ} {W q R : ℝ} (hn : n ≠ 0) (hr : r ≠ 0)
    (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hR : initializationEntryMarkovRadiusSharedQuantile n r W q ≤ R) :
    fullEntryGaussianFailureBudget n r
        (fullEntryGaussianTrainableThreshold n r (q / 16))
        (fullEntryGaussianTrainableThreshold n r (q / 16))
        (fullEntryGaussianOuterThreshold n r (q / 16))
        (fullEntryGaussianTrainableThreshold n r (q / 16)) +
      (1 / 3 : ℝ) *
          (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
        R ^ 2 ≤ q / 8 := by
  have hshared_pos : 0 < initializationEntryMarkovRadiusSharedQuantile n r W q := by
    unfold initializationEntryMarkovRadiusSharedQuantile
    positivity
  have hR_pos : 0 < R := lt_of_lt_of_le hshared_pos hR
  have hshared_nonneg : 0 ≤ initializationEntryMarkovRadiusSharedQuantile n r W q :=
    hshared_pos.le
  have hR_sq : initializationEntryMarkovRadiusSharedQuantile n r W q ^ 2 ≤ R ^ 2 := by
    nlinarith
  have hnum_nonneg : 0 ≤
      (1 / 3 : ℝ) *
        (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 := by
    positivity
  have hmark_le :
      (1 / 3 : ℝ) *
          (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
        R ^ 2 ≤
      (1 / 3 : ℝ) *
          (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
        initializationEntryMarkovRadiusSharedQuantile n r W q ^ 2 := by
    gcongr
  have hmark_shared := initializationEntryMarkovFailureBudget_eq_q_div_sixteen
    (n := n) (r := r) (W := W) (q := q) hn hq
  have hmark_le' :
      (1 / 3 : ℝ) *
          (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
        R ^ 2 ≤ q / 16 := hmark_le.trans_eq hmark_shared
  have hfull := fullEntryGaussianFailureBudget_le_sharedQuantile
    n r hn hr (δ := q / 16) (by positivity)
    (by
      have hcount : (2 : ℝ) ≤ (fullEntryGaussianCoordinateCount n r : ℝ) := by
        norm_num [fullEntryGaussianCoordinateCount]
        have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
        have hnr : 0 ≤ (n : ℝ) * (r : ℝ) := mul_nonneg hn0 hr0
        nlinarith
      nlinarith)
  calc
    fullEntryGaussianFailureBudget n r
          (fullEntryGaussianTrainableThreshold n r (q / 16))
          (fullEntryGaussianTrainableThreshold n r (q / 16))
          (fullEntryGaussianOuterThreshold n r (q / 16))
          (fullEntryGaussianTrainableThreshold n r (q / 16)) +
        (1 / 3 : ℝ) *
            (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
          R ^ 2 ≤
        q / 16 + q / 16 := by
      exact add_le_add hfull hmark_le'
    _ = q / 8 := by ring

end

end MMNNTrain
