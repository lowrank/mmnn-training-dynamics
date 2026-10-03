import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeBudgetCalibration

/-!
An economical scalar calibration for the fifth-power Gaussian small-ball
charge.  The residual radius is chosen so that the normalized one-coordinate
radius is `q / 16`; the fifth power is then automatically below `q / 8`.
-/

namespace MMNNTrain

noncomputable section

/-- A residual radius whose normalized small-ball factor is `q / 16`. -/
noncomputable def initializationResidualFloorSharedQuantile
    (sigma q : ℝ) : ℝ :=
  (q / 16) * (Real.sqrt (2 * Real.pi) * sigma) / 2

/-- The fifth-power small-ball charge at the shared residual quantile is at
most `q / 8`. -/
theorem initializationSmallBallFailureBudget_le_q_div_eight
    {sigma q : ℝ} (hsigma : 0 < sigma) (hq : 0 < q) (hq_le_one : q ≤ 1) :
    ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * initializationResidualFloorSharedQuantile sigma q)) ^ 5).toReal ≤
      q / 8 := by
  let S : ℝ := Real.sqrt (2 * Real.pi) * sigma
  have hS : 0 < S := by
    dsimp only [S]
    positivity
  have hres : 0 ≤ 2 * initializationResidualFloorSharedQuantile sigma q := by
    unfold initializationResidualFloorSharedQuantile
    positivity
  have hscale : S⁻¹ * (2 * initializationResidualFloorSharedQuantile sigma q) = q / 16 := by
    dsimp only [S]
    unfold initializationResidualFloorSharedQuantile
    field_simp [ne_of_gt hS]
  have hsmall_eq :
      ((ENNReal.ofReal S⁻¹ *
        ENNReal.ofReal (2 * initializationResidualFloorSharedQuantile sigma q)) ^ 5).toReal =
        (q / 16) ^ 5 := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hS.le),
      ENNReal.toReal_ofReal hres, hscale]
  have hq16_nonneg : 0 ≤ q / 16 := by positivity
  have hq16_le_one : q / 16 ≤ 1 := by nlinarith
  have hpow : (q / 16) ^ 5 ≤ q / 16 :=
    pow_le_of_le_one hq16_nonneg hq16_le_one (by norm_num)
  rw [show ((√(2 * Real.pi) * sigma)⁻¹ : ℝ) = S⁻¹ by rfl,
    hsmall_eq]
  nlinarith

end

end MMNNTrain
