import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelHoeffding

/-!
# Mixed old--new Gaussian feature kernel

The renewal term uses one outer feature on the post-kick curve and one on the
initial curve.  This file reduces its fixed-pair concentration to the existing
fixed-curve Hoeffding theorem by embedding the two vectors into a single
auxiliary curve at the source markers `0` and `1`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Population covariance between two, possibly different, hidden curves. -/
def postKickMixedCurvePopulationGaussianKernel
    (r : ℕ) (Theta Psi : ℝ → Fin r → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-((∑ i, (Theta x i - Psi y i) ^ 2) / (6 * (r : ℝ)))) / 2

/-- Width-normalized empirical covariance between two deterministic curves. -/
def postKickMixedCurveEmpiricalCovarianceKernel {n r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (x y : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k,
    Real.sin ((rows k).1 + ∑ i, (rows k).2 i * Theta x i) *
      Real.sin ((rows k).1 + ∑ i, (rows k).2 i * Psi y i)

/-- Empirical minus population mixed-kernel discrepancy. -/
def postKickMixedCurveCovarianceKernelDeviation {n r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (x y : ℝ) : ℝ :=
  postKickMixedCurveEmpiricalCovarianceKernel Theta Psi rows x y -
    postKickMixedCurvePopulationGaussianKernel r Theta Psi x y

/-- Auxiliary deterministic curve containing the selected new vector at `0`
and the selected old vector everywhere else. -/
def postKickMixedCurvePairEmbedding {r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ) (x y t : ℝ) : Fin r → ℝ :=
  if t = 0 then Theta x else Psi y

@[simp] theorem postKickMixedCurvePairEmbedding_zero {r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ) (x y : ℝ) :
    postKickMixedCurvePairEmbedding Theta Psi x y 0 = Theta x := by
  simp [postKickMixedCurvePairEmbedding]

@[simp] theorem postKickMixedCurvePairEmbedding_one {r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ) (x y : ℝ) :
    postKickMixedCurvePairEmbedding Theta Psi x y 1 = Psi y := by
  simp [postKickMixedCurvePairEmbedding]

theorem postKickFixedCurveEmpiricalCovarianceKernel_pairEmbedding
    {n r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (x y : ℝ) :
    postKickFixedCurveEmpiricalCovarianceKernel
        (postKickMixedCurvePairEmbedding Theta Psi x y) rows 0 1 =
      postKickMixedCurveEmpiricalCovarianceKernel Theta Psi rows x y := by
  unfold postKickFixedCurveEmpiricalCovarianceKernel
    postKickFixedCurveCovarianceRow
    postKickMixedCurveEmpiricalCovarianceKernel
  simp only [postKickMixedCurvePairEmbedding_zero,
    postKickMixedCurvePairEmbedding_one]

theorem postKickPopulationGaussianCovarianceKernel_pairEmbedding
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ) (x y : ℝ) :
    postKickPopulationGaussianCovarianceKernel r
        (postKickMixedCurvePairEmbedding Theta Psi x y) 0 1 =
      postKickMixedCurvePopulationGaussianKernel r Theta Psi x y := by
  unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
    postKickMixedCurvePopulationGaussianKernel
  simp only [postKickMixedCurvePairEmbedding_zero,
    postKickMixedCurvePairEmbedding_one]

theorem postKickFixedCurveCovarianceKernelDeviation_pairEmbedding
    {n r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (x y : ℝ) :
    postKickFixedCurveCovarianceKernelDeviation
        (postKickMixedCurvePairEmbedding Theta Psi x y) rows 0 1 =
      postKickMixedCurveCovarianceKernelDeviation Theta Psi rows x y := by
  unfold postKickFixedCurveCovarianceKernelDeviation
    postKickMixedCurveCovarianceKernelDeviation
  rw [postKickFixedCurveEmpiricalCovarianceKernel_pairEmbedding,
    postKickPopulationGaussianCovarianceKernel_pairEmbedding]

/-- Fixed deterministic old--new curve pairs have the same explicit
Hoeffding tail as the same-curve kernel. -/
theorem measureReal_postKickMixedCurveCovarianceKernelDeviation_absTail_le_explicit
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta Psi : ℝ → Fin r → ℝ) (x y : ℝ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | epsilon <
        |postKickMixedCurveCovarianceKernelDeviation Theta Psi rows x y|} ≤
      2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2)) := by
  simpa only [postKickFixedCurveCovarianceKernelDeviation_pairEmbedding] using
    measureReal_postKickFixedCurveCovarianceKernelDeviation_absTail_le_explicit
      hn hr (postKickMixedCurvePairEmbedding Theta Psi x y) 0 1 hepsilon

/-- A finite deterministic family of old--new curve/source-pair tests may be
union bounded before selecting either curve from the sampled outer rows. -/
theorem measureReal_iUnion_postKickMixedCurveCovarianceKernelDeviation_absTail_le_explicit
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) {I : Type*} [Fintype I]
    (Theta Psi : I → ℝ → Fin r → ℝ) (point : I → ℝ × ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (⋃ i, {rows | epsilon <
        |postKickMixedCurveCovarianceKernelDeviation
          (Theta i) (Psi i) rows (point i).1 (point i).2|}) ≤
      Fintype.card I * (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) := by
  let embedded : I → ℝ → Fin r → ℝ := fun i ↦
    postKickMixedCurvePairEmbedding (Theta i) (Psi i) (point i).1 (point i).2
  let markers : I → ℝ × ℝ := fun _ ↦ (0, 1)
  have htail := measureReal_iUnion_postKickFixedCurveCovarianceKernelDeviation_absTail_le
    hn hr embedded markers hepsilon
  rw [sum_postKickFixedCurveCovariance_subgaussianVariance_eq hn] at htail
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hexponent :
      -epsilon ^ 2 / (2 * (1 / (n : ℝ))) =
        -(epsilon ^ 2 * (n : ℝ) / 2) := by
    field_simp [hnreal]
  rw [hexponent] at htail
  simpa only [embedded, markers, postKickFixedCurveCovarianceKernelDeviation_pairEmbedding]
    using htail

/-- A squared old--new separation lower bound gives the expected exponential
renewal factor. -/
theorem postKickMixedCurvePopulationGaussianKernel_le_exp_of_separation
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ) (x y scale : ℝ)
    (hseparation : scale ≤
      (∑ i, (Theta x i - Psi y i) ^ 2) / (6 * (r : ℝ))) :
    postKickMixedCurvePopulationGaussianKernel r Theta Psi x y ≤
      Real.exp (-scale) / 2 := by
  unfold postKickMixedCurvePopulationGaussianKernel
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hseparation)) (by norm_num)

/-- The normalized Euclidean old--new separation used in the manuscript gives
the corresponding Gaussian renewal decay. -/
theorem postKickMixedCurvePopulationGaussianKernel_le_exp_sq_of_norm_separation
    {r : ℕ} (hr : r ≠ 0) (Theta Psi : ℝ → Fin r → ℝ)
    (x y separation : ℝ) (hseparation : 0 ≤ separation)
    (hnorm : separation ≤
      ‖(WithLp.toLp 2 (Theta x) : EuclideanSpace ℝ (Fin r)) -
        WithLp.toLp 2 (Psi y)‖ / Real.sqrt (r : ℝ)) :
    postKickMixedCurvePopulationGaussianKernel r Theta Psi x y ≤
      Real.exp (-(separation ^ 2 / 6)) / 2 := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hsqrtpos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrpos
  have hsqrtSq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) :=
    Real.sq_sqrt hrpos.le
  let S : ℝ := ∑ i, (Theta x i - Psi y i) ^ 2
  have hS : 0 ≤ S := by
    dsimp only [S]
    positivity
  have hnormEq :
      ‖(WithLp.toLp 2 (Theta x) : EuclideanSpace ℝ (Fin r)) -
          WithLp.toLp 2 (Psi y)‖ = Real.sqrt S := by
    rw [EuclideanSpace.norm_eq]
    simp [S, Real.norm_eq_abs, sq_abs]
  have hmul : separation * Real.sqrt (r : ℝ) ≤ Real.sqrt S := by
    rw [hnormEq] at hnorm
    exact (le_div_iff₀ hsqrtpos).mp hnorm
  have hmulSq : (separation * Real.sqrt (r : ℝ)) ^ 2 ≤ S := by
    have hsqrtS : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
    have hsqrtSSq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
    have hsquare := (sq_le_sq₀ (mul_nonneg hseparation hsqrtpos.le) hsqrtS).mpr hmul
    simpa only [hsqrtSSq] using hsquare
  have hscaled : separation ^ 2 * (r : ℝ) ≤ S := by
    rw [mul_pow, hsqrtSq] at hmulSq
    exact hmulSq
  apply postKickMixedCurvePopulationGaussianKernel_le_exp_of_separation
  rw [show separation ^ 2 / 6 =
      (separation ^ 2 * (r : ℝ)) / (6 * (r : ℝ)) by
    field_simp [ne_of_gt hrpos]]
  exact div_le_div_of_nonneg_right hscaled (by positivity)

end

end MMNNTrain
