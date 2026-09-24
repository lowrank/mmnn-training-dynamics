import MMNNTrain.InitializationPostKickAnalyticCurveNetChordGoodEvent
import MMNNTrain.InitializationKernelAdaptedChordGridGaussianQuantileAdmissibility
import MMNNTrain.ScheduleParameters

/-!
# Obstruction to the current post-kick score-radius calibration

The direct post-kick chord lower bound and the headline's first-kick correction
budget cannot coexist when the full-entry width envelope and the score radius
have their usual relative sizes. This is a scalar obstruction, independent of
the construction of the score event.
-/

namespace MMNNTrain

noncomputable section

/-- A minimal scalar incompatibility between the post-kick chord margin and
the first-kick correction budget. The hypotheses `1/2 ≤ nH` and `nH ≤ Q`
hold for the usual shared cap `H = A = B`, `Q = B + nA + coefficientSum`,
once the trainable Gaussian quantile is large enough. -/
theorem not_postKickScoreMargin_and_firstKickCorrection
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {H Q expansion scoreRadius : ℝ}
    (hH : 0 ≤ H) (hQ : (n : ℝ) * H ≤ Q)
    (hlarge : 1 / 2 ≤ (n : ℝ) * H)
    (hscoreNonneg : 0 ≤ scoreRadius) (hscoreSmall : scoreRadius ≤ 1) :
    ¬ (0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
          Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) ∧
        |etaKick n r expansion| * ((n : ℝ) + 1) * Q ≤ 1 / 8) := by
  intro ⟨hmargin, hcorrection⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrone : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hsqrt : 1 ≤ Real.sqrt (r : ℝ) := by
    simpa using Real.sqrt_le_sqrt hrone
  have hsqrtPos : 0 < Real.sqrt (r : ℝ) := lt_of_lt_of_le (by norm_num) hsqrt
  have hnHnonneg : 0 ≤ (n : ℝ) * H := mul_nonneg hnpos.le hH
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hscoreNonneg,
      Real.sqrt_mul (by positivity : 0 ≤ (r : ℝ)), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hnHnonneg] at hmargin
  have hmargin' : (n : ℝ) * H ≤ |expansion| * scoreRadius := by
    have h := sub_nonneg.mp hmargin
    have h' : Real.sqrt (r : ℝ) * ((n : ℝ) * H) ≤
        Real.sqrt (r : ℝ) * (|expansion| * scoreRadius) := by
      nlinarith [h]
    by_contra hnot
    have hstrict : |expansion| * scoreRadius < (n : ℝ) * H := lt_of_not_ge hnot
    have hpositive := mul_pos hsqrtPos (sub_pos.mpr hstrict)
    nlinarith
  have hlargeExpansion : 1 / 2 ≤ |expansion| := by
    have hcap : |expansion| * scoreRadius ≤ |expansion| := by
      exact mul_le_of_le_one_right (abs_nonneg _) hscoreSmall
    linarith
  have habsEta : |etaKick n r expansion| =
      Real.sqrt (r : ℝ) * |expansion| / (n : ℝ) := by
    unfold etaKick
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hnpos]
  rw [habsEta] at hcorrection
  have hQhalf : 1 / 2 ≤ Q := le_trans hlarge hQ
  have hQnonneg : 0 ≤ Q := le_trans (by norm_num) hQhalf
  have hproduct : |expansion| * Q ≤
      Real.sqrt (r : ℝ) * |expansion| / (n : ℝ) * ((n : ℝ) + 1) * Q := by
    have hstep : |expansion| * Q ≤
        Real.sqrt (r : ℝ) * |expansion| * Q := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt)
        (mul_nonneg (abs_nonneg expansion) hQnonneg)]
    have hstep' : Real.sqrt (r : ℝ) * |expansion| * Q ≤
        Real.sqrt (r : ℝ) * |expansion| / (n : ℝ) * ((n : ℝ) + 1) * Q := by
      have haux : Real.sqrt (r : ℝ) * |expansion| * Q ≤
          (Real.sqrt (r : ℝ) * |expansion| * ((n : ℝ) + 1) * Q) / (n : ℝ) := by
        apply (le_div_iff₀ hnpos).2
        nlinarith [mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg (r : ℝ)) (abs_nonneg expansion)) hQnonneg]
      convert haux using 1
      ring
    exact hstep.trans hstep'
  have hproductQuarter : 1 / 4 ≤ |expansion| * Q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlargeExpansion) (sub_nonneg.mpr hQhalf)]
  linarith

/-- At the standard equal trainable-coordinate caps `A = H = B`, the
post-kick margin and headline correction budget are incompatible as soon as
`nB ≥ 1/2` and the requested score radius is at most one. -/
theorem not_postKickScoreMargin_and_firstKickCorrection_equalCaps
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {B expansion scoreRadius : ℝ}
    (hB : 0 ≤ B) (hlarge : 1 / 2 ≤ (n : ℝ) * B)
    (hscoreNonneg : 0 ≤ scoreRadius) (hscoreSmall : scoreRadius ≤ 1) :
    ¬ (0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
          Real.sqrt ((r : ℝ) * ((n : ℝ) * B) ^ 2) ∧
        |etaKick n r expansion| * ((n : ℝ) + 1) *
          (B + (n : ℝ) * B + target.coefficientSum) ≤ 1 / 8) := by
  apply not_postKickScoreMargin_and_firstKickCorrection hn hr hB
  · linarith [target.coefficientSum_nonneg]
  · exact hlarge
  · exact hscoreNonneg
  · exact hscoreSmall

/-- The tracked centered-quantile bound implies `nB ≥ 1/2` at positive width. -/
theorem half_le_width_mul_fullEntryGaussianTrainableThreshold
    {n r : ℕ} (hn : 1 ≤ n) {delta : ℝ}
    (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 1) :
    1 / 2 ≤ (n : ℝ) * fullEntryGaussianTrainableThreshold n r delta := by
  have hcenter := fullEntryGaussianTrainableThreshold_center (r := r) hn hdelta hdeltaSmall
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hBnonneg : 0 ≤ fullEntryGaussianTrainableThreshold n r delta := Real.sqrt_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr hnOne) hBnonneg]

/-- The exact shared Gaussian trainable-coordinate cap rules out this pair of
post-kick headline hypotheses for every positive width and every
failure budget and score radius at most one. -/
theorem not_postKickScoreMargin_and_firstKickCorrection_sharedQuantile
    (target : RealTrigPolynomial) {n r : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    {delta expansion scoreRadius : ℝ}
    (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 1)
    (hscoreNonneg : 0 ≤ scoreRadius) (hscoreSmall : scoreRadius ≤ 1) :
    let B := fullEntryGaussianTrainableThreshold n r delta
    ¬ (0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (scoreRadius ^ 2) -
          Real.sqrt ((r : ℝ) * ((n : ℝ) * B) ^ 2) ∧
        |etaKick n r expansion| * ((n : ℝ) + 1) *
          (B + (n : ℝ) * B + target.coefficientSum) ≤ 1 / 8) := by
  dsimp only
  exact not_postKickScoreMargin_and_firstKickCorrection_equalCaps target
    (by omega : n ≠ 0) hr (Real.sqrt_nonneg _)
    (half_le_width_mul_fullEntryGaussianTrainableThreshold hn hdelta hdeltaSmall)
    hscoreNonneg hscoreSmall

#print axioms not_postKickScoreMargin_and_firstKickCorrection
#print axioms not_postKickScoreMargin_and_firstKickCorrection_equalCaps
#print axioms half_le_width_mul_fullEntryGaussianTrainableThreshold
#print axioms not_postKickScoreMargin_and_firstKickCorrection_sharedQuantile

end

end MMNNTrain
