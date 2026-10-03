import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffDiskEventCanonicalTail
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridCosineRate

/-!
# Scalar absorption for the zero-cutoff map tail

The two full-entry-sized charges, half disk charge, cubic-source Markov term,
and physical-amplitude exponential term fit one stronger inverse-log budget.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- The four calibrated zero-cutoff map failures fit the inverse-log budget
with one spare logarithmic power. -/
theorem eventually_zeroCutoffActualMap_failureCharges_le_logTail
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let q := logarithmicTailTolerance n (D + 5)
      (5 / 2 : ℝ) * q + 1 / (n : ℝ) ^ 2 + Real.exp (-(n : ℝ) / 4) ≤
        logarithmicTailTolerance n (D + 4) := by
  have hinv := eventually_const_div_width_lt_logarithmicTailTolerance
    1 (D + 5)
  have hexp := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    1 (1 / 4) (D + 5) 0 (by norm_num) (by norm_num) (by linarith)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    5 (D + 4) (by norm_num)
  filter_upwards [hinv, hexp, hscale, eventually_ge_atTop 2] with
    n hinv hexp hscale hn
  dsimp only at hinv hexp hscale ⊢
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpositive : (0 : ℝ) < n := by linarith
  have hsquare : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by linarith)
      (show (0 : ℝ) ≤ n - 1 by linarith)]
  have hpower : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2) hpositive).2
    nlinarith
  have hExp : Real.exp (-(n : ℝ) / 4) <
      logarithmicTailTolerance n (D + 5) := by
    simpa only [one_mul, pow_zero, mul_one,
      show -(1 / 4 : ℝ) * (n : ℝ) = -(n : ℝ) / 4 by ring] using hexp
  have hInv : 1 / (n : ℝ) ^ 2 < logarithmicTailTolerance n (D + 5) :=
    lt_of_le_of_lt hpower (by simpa only [one_div] using hinv)
  have hscale' : 5 * logarithmicTailTolerance n (D + 5) <
      logarithmicTailTolerance n (D + 4) := by
    simpa only [show D + 4 + 1 = D + 5 by ring] using hscale
  have hq : 0 ≤ logarithmicTailTolerance n (D + 5) :=
    (logarithmicTailTolerance_pos (by omega : 1 < n) (D + 5)).le
  linarith

#print axioms eventually_zeroCutoffActualMap_failureCharges_le_logTail

end

end MMNNTrain
