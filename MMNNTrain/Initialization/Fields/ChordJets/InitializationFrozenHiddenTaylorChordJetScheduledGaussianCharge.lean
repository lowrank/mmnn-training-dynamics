import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankMeshCardinality

/-!
# Scheduled Gaussian charge of the chord chart and node grid

The width-cutoff endpoint mesh is polynomial in width. Its quadratic node
count is absorbed by the rank-dimensional Gaussian lower-tail exponent.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- Both the chart upper tail and the full endpoint-grid lower tail fit an
inverse-logarithmic budget at the manuscript's logarithmic hidden rank. -/
theorem eventually_frozenChordJet_chart_add_gridGaussianCharge_lt
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N :=
        initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          n r (n : ℝ) 1
      Real.exp (-(r : ℝ)) +
        ((N + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(r : ℝ) / 32) <
          2 * logarithmicTailTolerance n D := by
  have hchart :=
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR 1 1 D 0 (by norm_num) (by norm_num) hD
  have hgrid := eventually_logarithmicRankMesh_gridSquared_mul_exp_neg_rank_lt
    hR (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 32) hD
  filter_upwards [hchart, hgrid] with n hchart hgrid
  dsimp only
  have hchart' : Real.exp (-(logarithmicHiddenRank R n : ℝ)) <
      logarithmicTailTolerance n D := by
    simpa only [one_mul, pow_zero, mul_one] using hchart
  have hgrid' :
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        n (logarithmicHiddenRank R n) (n : ℝ) 1 + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(logarithmicHiddenRank R n : ℝ) / 32) <
        logarithmicTailTolerance n D := by
    convert hgrid using 1 <;> ring
  linarith

#print axioms eventually_frozenChordJet_chart_add_gridGaussianCharge_lt

end

end MMNNTrain
