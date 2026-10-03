import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffActualMapCanonicalTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffNullFieldProbability

/-!
# A single radius for the zero-cutoff three-way error

The small-field radius dominates the faster null and actual-map radii at
width at least one. This keeps the final first-kick comparison economical.
-/

namespace MMNNTrain

noncomputable section

/-- The sum of the three canonical error radii is at most the displayed
small-field scale with coefficient twenty-two. -/
theorem zeroCutoff_threeWayRadius_le_twentyTwo
    (n : ℕ) (hn : 1 ≤ n) :
    20 * (n : ℝ) ^ (-(1 : ℝ) / 400) +
      (n : ℝ) ^ (-(1 : ℝ) / 100) + 1 / (n : ℝ) ^ 9 ≤
        22 * (n : ℝ) ^ (-(1 : ℝ) / 400) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hnull : (n : ℝ) ^ (-(1 : ℝ) / 100) ≤
      (n : ℝ) ^ (-(1 : ℝ) / 400) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hmap : 1 / (n : ℝ) ^ 9 ≤ (n : ℝ) ^ (-(1 : ℝ) / 400) := by
    convert Real.rpow_le_rpow_of_exponent_le hn1
      (show -(9 : ℝ) ≤ -(1 : ℝ) / 400 by norm_num) using 1
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  linarith

#print axioms zeroCutoff_threeWayRadius_le_twentyTwo

end

end MMNNTrain
