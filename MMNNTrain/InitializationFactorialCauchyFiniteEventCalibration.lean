import MMNNTrain.InitializationFactorialCauchyDimensionFreeExponent

/-!
Numerical calibration of a finite positive-order factorial-Cauchy threshold
family.  This file proves only the scaled normalized-exponent inequality; it
does not form an event or an ENNReal union bound.
-/

namespace MMNNTrain

noncomputable section

/-- The logarithmic amplitude that allocates a failure budget `δ` over `r * s`
finite positive-order Taylor coordinates. -/
def factorialCauchyFiniteEventAmplitude (r s : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt ((512 / 3 : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ) / δ))

/-- The factorial-Cauchy threshold at one order after finite-family logarithmic
calibration. -/
def factorialCauchyFiniteEventThreshold (r s : ℕ) (δ : ℝ) (m : ℕ) : ℝ :=
  factorialCauchyFiniteEventAmplitude r s δ * factorialCauchyThreshold m

/-- The calibrated finite-family threshold has normalized Gaussian exponent at
least the logarithm of the reciprocal per-coordinate failure share. -/
theorem factorialCauchyFiniteEventThreshold_gaussian_exponent_ge_log
    (r s : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 2 * (r : ℝ) * (s : ℝ)) (m : ℕ) :
    Real.log (2 * (r : ℝ) * (s : ℝ) / δ) ≤
      factorialCauchyFiniteEventThreshold r s δ m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3)) := by
  have hrReal : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hsReal : 0 < (s : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hs
  have hratioPos : 0 < 2 * (r : ℝ) * (s : ℝ) / δ := by positivity
  have hratioOne : 1 ≤ 2 * (r : ℝ) * (s : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_mul] using hδle
  have hlog : 0 ≤ Real.log (2 * (r : ℝ) * (s : ℝ) / δ) :=
    Real.log_nonneg hratioOne
  have hrad : 0 ≤ (512 / 3 : ℝ) *
      Real.log (2 * (r : ℝ) * (s : ℝ) / δ) :=
    mul_nonneg (by norm_num) hlog
  have hsq : factorialCauchyFiniteEventAmplitude r s δ ^ 2 =
      (512 / 3 : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ) / δ) := by
    unfold factorialCauchyFiniteEventAmplitude
    exact Real.sq_sqrt hrad
  have hbase := factorialCauchyThreshold_gaussian_exponent_ge_three_div_512 m
  calc
    Real.log (2 * (r : ℝ) * (s : ℝ) / δ) =
        ((512 / 3 : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ) / δ)) *
          (3 / 512 : ℝ) := by ring
    _ = factorialCauchyFiniteEventAmplitude r s δ ^ 2 * (3 / 512 : ℝ) := by
      rw [hsq]
    _ ≤ factorialCauchyFiniteEventAmplitude r s δ ^ 2 *
        (factorialCauchyThreshold m ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) :=
      mul_le_mul_of_nonneg_left hbase (sq_nonneg _)
    _ = factorialCauchyFiniteEventThreshold r s δ m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3)) := by
      unfold factorialCauchyFiniteEventThreshold
      rw [mul_pow]
      ring

end

end MMNNTrain
