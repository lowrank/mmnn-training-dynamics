import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate

/-!
# Scheduled charge for physical output-amplitude energy

The physical energy cap adds one `exp (-n/4)` charge. This independent
calibration shows that the charge fits any inverse-logarithmic budget.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- The unit physical-amplitude energy exception eventually fits below any
inverse-logarithmic tolerance. -/
theorem eventually_physicalOutputAmplitudeEnergyCharge_lt_logarithmicTailTolerance
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n : ℝ) / 4) < logarithmicTailTolerance n D := by
  have hrate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    1 (1 / 4) D 0 (by norm_num) (by norm_num) hD
  filter_upwards [hrate] with n hrate
  simpa only [one_mul, pow_zero, mul_one,
    show -(n : ℝ) / 4 = -(1 / 4 : ℝ) * (n : ℝ) by ring] using hrate

#print axioms eventually_physicalOutputAmplitudeEnergyCharge_lt_logarithmicTailTolerance

end

end MMNNTrain
