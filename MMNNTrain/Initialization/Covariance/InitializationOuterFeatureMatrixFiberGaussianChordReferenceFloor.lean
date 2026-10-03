import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceRaw

/-!
A rank-uniform lower floor for the deterministic Gaussian chord reference on
the compactified source square.  This removes a finite-grid minimum from
future mesh calibration; it supplies no determinant margin or probability
estimate.
-/

namespace MMNNTrain

noncomputable section

/-- On `[-1,1]^2`, the deterministic Gaussian chord reference stays above the
explicit rank-uniform floor `exp (-2 / 9) / 2`. -/
theorem
    exp_neg_two_ninth_div_two_le_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
    {n r : ℕ} (k : Fin n) (hn : 0 < n) (hr : 0 < r) {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (-(2 / 9 : ℝ)) / 2 ≤
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
  let a : ℝ := (outerWeightVariance r : ℝ) *
    (Real.toNNReal ((trainableVariance n : ℝ) * (n : ℝ) * (x - y) ^ 2) : ℝ)
  let c : ℝ := 4 / (9 * (r : ℝ))
  have hxy : (x - y) ^ 2 ≤ 4 := by
    rcases hx with ⟨hx₁, hx₂⟩
    rcases hy with ⟨hy₁, hy₂⟩
    have hleft : 0 ≤ x - y + 2 := by linarith
    have hright : 0 ≤ 2 - (x - y) := by linarith
    nlinarith [mul_nonneg hleft hright]
  have hin_nonneg : 0 ≤ (trainableVariance n : ℝ) * (n : ℝ) * (x - y) ^ 2 := by
    positivity
  have ha_nonneg : 0 ≤ a := by
    dsimp only [a]
    positivity
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hrreal : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    positivity
  have ha_le : a ≤ c := by
    dsimp only [a, c]
    rw [Real.coe_toNNReal _ hin_nonneg, outerWeightVariance_coe, trainableVariance_coe]
    calc
      1 / (3 * (r : ℝ)) * (1 / (3 * (n : ℝ)) * (n : ℝ) * (x - y) ^ 2) =
          (x - y) ^ 2 / (9 * (r : ℝ)) := by
            field_simp [hnreal, hrreal]
            ring
      _ ≤ 4 / (9 * (r : ℝ)) := by
        exact (div_le_div_iff_of_pos_right (by positivity : 0 < 9 * (r : ℝ))).mpr hxy
  have hbase : 0 < 1 + a := by linarith
  have hroot : Real.sqrt (1 + a) ≤ Real.exp (c / 2) := by
    calc
      Real.sqrt (1 + a) ≤ Real.sqrt (Real.exp a) :=
        Real.sqrt_le_sqrt (by simpa [add_comm] using Real.add_one_le_exp a)
      _ = Real.exp (a / 2) := (Real.exp_half a).symm
      _ ≤ Real.exp (c / 2) := Real.exp_le_exp.mpr (by linarith)
  have hfactor : Real.exp (-c / 2) ≤ (Real.sqrt (1 + a))⁻¹ := by
    rw [show -c / 2 = -(c / 2) by ring, Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (Real.sqrt_pos.2 hbase)).mpr hroot
  have hproduct_raw : (∏ _ : Fin r, Real.exp (-c / 2)) ≤
      ∏ _ : Fin r, (Real.sqrt (1 + a))⁻¹ := by
    apply Finset.prod_le_prod
    · intro _ _
      exact (Real.exp_pos _).le
    · intro _ _
      exact hfactor
  have hproduct : (Real.exp (-c / 2)) ^ r ≤ ∏ _ : Fin r, (Real.sqrt (1 + a))⁻¹ := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hproduct_raw
  have hexp : Real.exp (-(2 / 9 : ℝ)) = (Real.exp (-c / 2)) ^ r := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [c]
    field_simp [hrreal]
    ring
  calc
    Real.exp (-(2 / 9 : ℝ)) / 2 = (Real.exp (-c / 2)) ^ r / 2 := by rw [hexp]
    _ ≤ (∏ _ : Fin r, (Real.sqrt (1 + a))⁻¹) / 2 :=
      div_le_div_of_nonneg_right hproduct (by norm_num)
    _ ≤ initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
      simpa only [a] using fixedBlock_quadraticProfile_le_gaussianChordReferenceKernel k x y

/-- The same floor holds at every node of a positive-resolution compactified source grid. -/
theorem
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_grid_lower_floor
    {n r N : ℕ} (k : Fin n) (hn : 0 < n) (hr : 0 < r) (hN : 0 < N)
    {x y : ℝ} (hx : x ∈ compactifiedChordSourceGrid N)
    (hy : y ∈ compactifiedChordSourceGrid N) :
    Real.exp (-(2 / 9 : ℝ)) / 2 ≤
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y :=
  exp_neg_two_ninth_div_two_le_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
    k hn hr (mem_Icc_of_mem_compactifiedChordSourceGrid hN hx)
    (mem_Icc_of_mem_compactifiedChordSourceGrid hN hy)

end

end MMNNTrain
