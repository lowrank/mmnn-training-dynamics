import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridRankDecay

/-!
The profile Hoeffding part of the relative-band tail also survives the
quadratically growing diagonal compactified mesh.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- With profile tolerance `9 rho t`, the grid-squared profile Hoeffding
charge tends to zero along the common width-rank-cutoff diagonal. -/
theorem tendsto_diagonalMesh_gridSquared_mul_profileHoeffdingCharge_zero
    {a rho : ℝ} (ha : 0 < a) (hrho : 0 < rho) :
    Tendsto (fun t : ℕ ↦
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.exp (-(9 * rho * (t : ℝ)) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin t)),
            boundedIntervalSubgaussianVariance 0 4)))) atTop (𝓝 0) := by
  let c : ℝ := 81 * rho ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hdecay := tendsto_diagonalMesh_gridSquared_mul_exp_neg_mul_zero ha
    (by norm_num : (0 : ℝ) ≤ 2) hc
  apply hdecay.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ht)
  have hsum : (∑ _j ∈ (Finset.univ : Finset (Fin t)),
      boundedIntervalSubgaussianVariance 0 4) = (4 : NNReal) * (t : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hquadratic : (9 * rho * (t : ℝ)) ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = c * (t : ℝ) := by
    rw [hsum]
    dsimp only [c]
    push_cast
    field_simp
    ring
  have hquadratic_neg : -(9 * rho * (t : ℝ)) ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = -(c * (t : ℝ)) := by
    rw [show -(9 * rho * (t : ℝ)) ^ 2 /
        (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
          boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -((9 * rho * (t : ℝ)) ^ 2 /
          (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
            boundedIntervalSubgaussianVariance 0 4) : ℝ))) by ring]
    rw [hquadratic]
  rw [hquadratic_neg]

/-- The diagonal grid-weighted profile Hoeffding charge obeys every fixed
inverse-logarithmic failure budget. -/
theorem eventually_diagonalMesh_gridSquared_mul_profileHoeffdingCharge_lt_logarithmicTailTolerance
    {a rho D : ℝ} (ha : 0 < a) (hrho : 0 < rho) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.exp (-(9 * rho * (t : ℝ)) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin t)),
            boundedIntervalSubgaussianVariance 0 4))) < logarithmicTailTolerance t D := by
  let c : ℝ := 81 * rho ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hrate :=
    eventually_diagonalMesh_gridSquared_mul_exp_neg_mul_lt_logarithmicTailTolerance
      ha (by norm_num : (0 : ℝ) ≤ 2) hc hD
  filter_upwards [eventually_gt_atTop 0, hrate] with t ht hrate
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ht)
  have hsum : (∑ _j ∈ (Finset.univ : Finset (Fin t)),
      boundedIntervalSubgaussianVariance 0 4) = (4 : NNReal) * (t : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hquadratic : (9 * rho * (t : ℝ)) ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = c * (t : ℝ) := by
    rw [hsum]
    dsimp only [c]
    push_cast
    field_simp
    ring
  have hquadratic_neg : -(9 * rho * (t : ℝ)) ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = -(c * (t : ℝ)) := by
    rw [show -(9 * rho * (t : ℝ)) ^ 2 /
        (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
          boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -((9 * rho * (t : ℝ)) ^ 2 /
          (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
            boundedIntervalSubgaussianVariance 0 4) : ℝ))) by ring]
    rw [hquadratic]
  simpa only [hquadratic_neg] using hrate

end

end MMNNTrain
