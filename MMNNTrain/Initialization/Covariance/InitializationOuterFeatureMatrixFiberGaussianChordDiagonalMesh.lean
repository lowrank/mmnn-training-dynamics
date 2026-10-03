import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMeshExplicitResolution
import MMNNTrain.Scaffold.Analysis.Asymptotics.PolynomialExponentialNatDecay

/-!
Diagonal width-rank-cutoff calibration for the compactified Gaussian-chord mesh.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- On the diagonal width-rank-cutoff choice, the inverse-resolution mesh
coefficient is quadratic in the common natural parameter. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient_diagonal
    {t : ℕ} (ht : t ≠ 0) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient t t (t : ℝ) =
      (8 / 3 : ℝ) * (t : ℝ) ^ 2 := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient
  rw [outerWeightVariance_coe]
  have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring

/-- The diagonal all-row energy charge tends to zero. -/
theorem tendsto_diagonalGaussianChord_energyCharge_zero :
    Tendsto (fun t : ℕ ↦ 2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)))
      atTop (𝓝 0) := by
  have h := tendsto_natCast_pow_mul_exp_neg_mul_atTop_nhds_zero 2
    (by norm_num : (0 : ℝ) < 3 / 2)
  have hscaled : Tendsto (fun t : ℕ ↦ (2 : ℝ) *
      ((t : ℝ) ^ 2 * Real.exp (-((3 / 2 : ℝ) * (t : ℝ))))) atTop (𝓝 ((2 : ℝ) * 0)) :=
    tendsto_const_nhds.mul h
  simpa only [mul_zero] using hscaled.congr'
    (Filter.Eventually.of_forall fun t ↦ by
      ring_nf)

/-- Every positive mesh budget admits a common width, rank, cutoff, and
explicitly quadratically bounded mesh resolution whose compactified mesh
excess is smaller than that budget. -/
theorem exists_diagonalGaussianChord_meshExcess_lt
    {a : ℝ} (ha : 0 < a) :
    ∃ t N : ℕ, 5 ≤ t ∧ 0 < N ∧
      (N : ℝ) < 2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 2 ∧
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N (t : ℝ) <
        a := by
  obtain ⟨t, ht, henergy⟩ := ((eventually_ge_atTop 5).and
    (tendsto_diagonalGaussianChord_energyCharge_zero.eventually
      (Iio_mem_nhds (half_pos ha)))) |>.exists
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    t t (t : ℝ) a
  have hN : 0 < N := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      t t (t : ℝ) a
  have hmesh : initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
      t t N (t : ℝ) < a := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess_lt_of_choice
      htpos htpos (Nat.cast_nonneg _) ha henergy
  have hbound : (N : ℝ) <
      2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 2 := by
    have hchoice := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_lt
      t t (tau := (t : ℝ)) (a := a) (Nat.cast_nonneg _) ha
    rw [initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient_diagonal
      htpos.ne'] at hchoice
    exact hchoice
  exact ⟨t, N, ht, hN, hbound, hmesh⟩

end

end MMNNTrain
