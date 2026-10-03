import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate

/-!
# Fixed-grid cosine-image charge at inverse-logarithmic rate

The strong cosine-image estimate is of order `1 / n`. Since the adapted
endpoint grid can be fixed independently of width, this charge beats every
fixed inverse-logarithmic tolerance even after the grid union bound.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- Every fixed multiple of inverse width is eventually smaller
than any fixed inverse-logarithmic tail tolerance. -/
theorem eventually_const_div_width_lt_logarithmicTailTolerance
    (K D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      K / (n : ℝ) < logarithmicTailTolerance n D := by
  have hsmallBase :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ D) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) :=
    (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hsmall :
      (fun n : ℕ ↦ (K + 1) * (Real.log (n : ℝ)) ^ D) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    simpa only [Real.rpow_one] using hsmallBase.const_mul_left (K + 1)
  filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop 1] with n hsmall hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hpow : 0 < (Real.log (n : ℝ)) ^ D := Real.rpow_pos_of_pos hlog D
  have hbound : (K + 1) * (Real.log (n : ℝ)) ^ D ≤ (n : ℝ) := by
    calc
      (K + 1) * (Real.log (n : ℝ)) ^ D ≤
          |(K + 1) * (Real.log (n : ℝ)) ^ D| := le_abs_self _
      _ ≤ |(n : ℝ)| := by simpa only [Real.norm_eq_abs] using hsmall
      _ = (n : ℝ) := abs_of_pos hnReal
  have hstrict : K * (Real.log (n : ℝ)) ^ D < (n : ℝ) := by nlinarith
  unfold logarithmicTailTolerance
  rw [Real.rpow_neg hlog.le, ← one_div]
  exact (div_lt_div_iff₀ hnReal hpow).mpr (by nlinarith [hstrict])

/-- The full fixed endpoint-grid cardinality times the strong cosine-image
charge is negligible at every inverse-logarithmic rate. -/
theorem eventually_fixedAdaptedChordGrid_cosineImageCharge_lt_logarithmicTailTolerance
    (N : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (((N + 1) ^ 2 : ℕ) : ℝ) * (20 / ((n : ℝ) * epsilon ^ 2)) <
        logarithmicTailTolerance n D := by
  have hrate := eventually_const_div_width_lt_logarithmicTailTolerance
    (20 * (((N + 1) ^ 2 : ℕ) : ℝ) / epsilon ^ 2) D
  filter_upwards [hrate, eventually_gt_atTop 0] with n hrate hn
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hepsilonNe : epsilon ≠ 0 := hepsilon.ne'
  convert hrate using 1
  field_simp

end

end MMNNTrain
