import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridProfileDecay
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Diagonal exponential decay for the five-test entrywise Hoeffding charge.

A fixed positive normalized determinant floor permits an entry tolerance
linear in the common width.  Since the five-test covariance entries are
bounded in `[-1,1]`, their Hoeffding charge then decays exponentially along
the diagonal.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The five-test entrywise Hoeffding charge at a linear diagonal tolerance
tends to zero. -/
theorem tendsto_diagonal_trigonometricFiveHoeffdingCharge_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t : ℕ ↦
      50 * Real.exp (-((t : ℝ) * d / 12500) ^ 2 /
        (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)))
      atTop (𝓝 0) := by
  let c : ℝ := d ^ 2 / (2 * 12500 ^ 2)
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hraw : Tendsto (fun t : ℕ ↦ Real.exp (-(c * (t : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hscaled : Tendsto (fun t : ℕ ↦ 50 * Real.exp (-(c * (t : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hraw : Tendsto (fun t : ℕ ↦
        (50 : ℝ) * Real.exp (-(c * (t : ℝ)))) atTop (𝓝 ((50 : ℝ) * 0)))
  apply hscaled.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ht)
  have hsum : (∑ _k : Fin t,
      boundedIntervalSubgaussianVariance (-1) 1) = (1 : NNReal) * (t : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
  have hquadratic : ((t : ℝ) * d / 12500) ^ 2 /
      (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        c * (t : ℝ) := by
    rw [hsum]
    dsimp only [c]
    push_cast
    field_simp
  have hquadratic_neg : -((t : ℝ) * d / 12500) ^ 2 /
      (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        -(c * (t : ℝ)) := by
    rw [show -((t : ℝ) * d / 12500) ^ 2 /
        (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        -(((t : ℝ) * d / 12500) ^ 2 /
          (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ))) by
          ring]
    rw [hquadratic]
  rw [hquadratic_neg]

/-- Any fixed positive exponential rate beats the inverse logarithmic
schedule.  This is the reusable scalar comparison used by the five-row
Hoeffding charge. -/
theorem eventually_mul_exp_neg_mul_lt_logarithmicTailTolerance
    (K c D : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      K * Real.exp (-c * (t : ℝ)) < logarithmicTailTolerance t D := by
  simpa using eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    K c D 0 hK hc hD

/-- The five-row entrywise Hoeffding charge obeys every prescribed inverse
logarithmic failure budget along the diagonal. -/
theorem eventually_diagonal_trigonometricFiveHoeffdingCharge_lt_logarithmicTailTolerance
    {d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      50 * Real.exp (-((t : ℝ) * d / 12500) ^ 2 /
        (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1)) <
        logarithmicTailTolerance t D := by
  let c : ℝ := d ^ 2 / (2 * 12500 ^ 2)
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hrate := eventually_mul_exp_neg_mul_lt_logarithmicTailTolerance
    50 c D (by norm_num) hc hD
  filter_upwards [eventually_gt_atTop 1, hrate] with t ht hrate
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans (by norm_num) ht))
  have hsum : (∑ _k : Fin t,
      boundedIntervalSubgaussianVariance (-1) 1) = (1 : NNReal) * (t : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
  have hquadratic : ((t : ℝ) * d / 12500) ^ 2 /
      (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        c * (t : ℝ) := by
    rw [hsum]
    dsimp only [c]
    push_cast
    field_simp
  have hquadratic_neg : -((t : ℝ) * d / 12500) ^ 2 /
      (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        -(c * (t : ℝ)) := by
    rw [show -((t : ℝ) * d / 12500) ^ 2 /
        (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        -(((t : ℝ) * d / 12500) ^ 2 /
          (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ))) by ring]
    rw [hquadratic]
  rw [hquadratic_neg]
  convert hrate using 1 <;> ring

/-- Twice the five-row entrywise Hoeffding charge still obeys every prescribed
inverse-logarithmic budget, leaving half the budget for the mesh ledger. -/
theorem eventually_two_mul_diagonal_trigonometricFiveHoeffdingCharge_lt_logarithmicTailTolerance
    {d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      2 * (50 * Real.exp (-((t : ℝ) * d / 12500) ^ 2 /
        (2 * ∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1))) <
        logarithmicTailTolerance t D := by
  let c : ℝ := d ^ 2 / (2 * 12500 ^ 2)
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hrate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    100 c D 0 (by norm_num) hc hD
  filter_upwards [eventually_gt_atTop 1, hrate] with t ht hrate
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans (by norm_num) ht))
  have hsum : (∑ _k : Fin t,
      boundedIntervalSubgaussianVariance (-1) 1) = (1 : NNReal) * (t : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
  have hquadratic : ((t : ℝ) * d / 12500) ^ 2 /
      (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        c * (t : ℝ) := by
    rw [hsum]
    dsimp only [c]
    push_cast
    field_simp
  have hquadratic_neg : -((t : ℝ) * d / 12500) ^ 2 /
      (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        -(c * (t : ℝ)) := by
    rw [show -((t : ℝ) * d / 12500) ^ 2 /
        (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        -(((t : ℝ) * d / 12500) ^ 2 /
          (2 * (↑(∑ _k : Fin t, boundedIntervalSubgaussianVariance (-1) 1) : ℝ))) by ring]
    rw [hquadratic]
  rw [hquadratic_neg]
  convert hrate using 1 <;> ring

end

end MMNNTrain
