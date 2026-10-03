import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge

/-!
Polynomial decay of the variance-free relative-band Chernoff charge.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The variance-free relative-band charge is an exact sum of two geometric
sequences. -/
theorem uniformFixedBlockGaussianChordRelativeBandUniversalCharge_eq_geometric
    (r : ℕ) {delta : ℝ} (hdelta : 0 < delta) (_hdelta_lt_one : delta < 1) :
    uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta =
      (Real.exp (-delta / 2) * Real.sqrt (1 + delta)) ^ r +
      (Real.exp (delta / 2) * Real.sqrt (1 - delta)) ^ r := by
  unfold uniformFixedBlockGaussianChordRelativeBandUniversalCharge
  rw [show -(delta * (r : ℝ) / 2) = (r : ℝ) * (-delta / 2) by ring]
  rw [Real.exp_nat_mul]
  rw [show delta * (r : ℝ) / 2 = (r : ℝ) * (delta / 2) by ring]
  rw [Real.exp_nat_mul]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show 1 / (1 + delta) = (1 + delta)⁻¹ by field_simp]
  rw [show 1 / (1 - delta) = (1 - delta)⁻¹ by field_simp]
  simp only [Real.sqrt_inv, inv_inv]
  rw [mul_pow, mul_pow]

/-- Every fixed polynomial factor is dominated by the relative-band rank
Chernoff decay. -/
theorem tendsto_rankPower_mul_uniformFixedBlockGaussianChordRelativeBandUniversalCharge_zero
    (k : ℕ) {delta : ℝ} (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) ^ k *
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta) atTop (𝓝 0) := by
  let plus : ℝ := Real.exp (-delta / 2) * Real.sqrt (1 + delta)
  let minus : ℝ := Real.exp (delta / 2) * Real.sqrt (1 - delta)
  have hplus_nonneg : 0 ≤ plus := by
    dsimp only [plus]
    positivity
  have hminus_nonneg : 0 ≤ minus := by
    dsimp only [minus]
    positivity
  have hsqrt_plus : Real.sqrt (1 + delta) < Real.exp (delta / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_lt_sqrt (by linarith) (by
      simpa [add_comm] using Real.add_one_lt_exp (ne_of_gt hdelta))
  have hsqrt_minus : Real.sqrt (1 - delta) < Real.exp (-delta / 2) := by
    rw [Real.exp_half]
    apply Real.sqrt_lt_sqrt (by linarith)
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hdelta))
    nlinarith
  have hplus_lt_one : plus < 1 := by
    calc
      plus < Real.exp (-delta / 2) * Real.exp (delta / 2) := by
        dsimp only [plus]
        gcongr
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hminus_lt_one : minus < 1 := by
    calc
      minus < Real.exp (delta / 2) * Real.exp (-delta / 2) := by
        dsimp only [minus]
        gcongr
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hplus_tend : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ k * plus ^ r)
      atTop (𝓝 0) := by
    simpa only [abs_of_nonneg hplus_nonneg] using
      tendsto_pow_const_mul_const_pow_of_abs_lt_one k
        (show |plus| < 1 by simpa only [abs_of_nonneg hplus_nonneg] using hplus_lt_one)
  have hminus_tend : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ k * minus ^ r)
      atTop (𝓝 0) := by
    simpa only [abs_of_nonneg hminus_nonneg] using
      tendsto_pow_const_mul_const_pow_of_abs_lt_one k
        (show |minus| < 1 by simpa only [abs_of_nonneg hminus_nonneg] using hminus_lt_one)
  have hsum := hplus_tend.add hminus_tend
  have heq : (fun r : ℕ ↦ (r : ℝ) ^ k * plus ^ r + (r : ℝ) ^ k * minus ^ r) =ᶠ[atTop]
      fun r ↦ (r : ℝ) ^ k * uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta := by
    filter_upwards with r
    rw [uniformFixedBlockGaussianChordRelativeBandUniversalCharge_eq_geometric r hdelta
      hdelta_lt_one]
    change (r : ℝ) ^ k * plus ^ r + (r : ℝ) ^ k * minus ^ r =
      (r : ℝ) ^ k * (plus ^ r + minus ^ r)
    ring
  simpa only [add_zero] using hsum.congr' heq

end

end MMNNTrain
