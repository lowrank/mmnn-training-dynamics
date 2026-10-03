import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordConditionalLowTail

/-!
A uniform conditional lower tail for the Gaussian hidden-chord kernel.

The bounded sine chord gives a deterministic `4 / 3` variance envelope.  At
the fixed positive-Laplace parameter `1 / 2`, this makes the Chernoff
admissibility condition uniform in the common block.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The variance proxy of every fixed-block sine chord is at most `4 / 3`. -/
theorem uniformFixedBlockHiddenChordVarianceProxy_le_four_div_three
    {n : ℕ} (x y : ℝ) (u : UniformFixedBlock n) (hn : n ≠ 0) :
    (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
      (Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ) ≤ 4 / 3 := by
  let s : ℝ := ∑ j,
    (Real.sin (u.1 j * x + u.2.1 j) -
      Real.sin (u.1 j * y + u.2.1 j)) ^ 2
  have hs_nonneg : 0 ≤ s := by
    dsimp only [s]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hterm (j : Fin n) :
      (Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)) ^ 2 ≤ 4 := by
    have habs : |Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)| ≤ 2 := by
      calc
        |Real.sin (u.1 j * x + u.2.1 j) - Real.sin (u.1 j * y + u.2.1 j)| ≤
            |Real.sin (u.1 j * x + u.2.1 j)| + |Real.sin (u.1 j * y + u.2.1 j)| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            (abs_add_le (Real.sin (u.1 j * x + u.2.1 j))
              (-Real.sin (u.1 j * y + u.2.1 j)))
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    have hsq : (Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)) ^ 2 ≤ (2 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by simpa using habs)
    norm_num at hsq ⊢
    exact hsq
  have hs_le : s ≤ (n : ℝ) * 4 := by
    calc
      s ≤ ∑ _j : Fin n, (4 : ℝ) := by
        dsimp only [s]
        exact Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) * 4 := by simp
  have hvariance_nonneg : 0 ≤ (trainableVariance n : ℝ) * s :=
    mul_nonneg NNReal.zero_le_coe hs_nonneg
  change (Real.toNNReal ((trainableVariance n : ℝ) * s) : ℝ) ≤ 4 / 3
  rw [Real.coe_toNNReal _ hvariance_nonneg, trainableVariance_coe]
  have hn_real : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    1 / (3 * (n : ℝ)) * s ≤ 1 / (3 * (n : ℝ)) * ((n : ℝ) * 4) :=
      mul_le_mul_of_nonneg_left hs_le (by positivity)
    _ = 4 / 3 := by field_simp

/-- The lower-tail Chernoff charge has a common `c = 1 / 2` envelope over all
fixed uniform blocks. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_lowTail_measureReal_le_uniform
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (x y threshold : ℝ)
    (u : UniformFixedBlock n) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      {t | t < uniformFixedBlockGaussianChordHighTailLevel r threshold} ≤
      Real.exp (-threshold / 4) *
        ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
  let v : ℝ := Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
    (Real.sin (u.1 j * x + u.2.1 j) -
      Real.sin (u.1 j * y + u.2.1 j)) ^ 2)
  have hv : v ≤ 4 / 3 := by
    simpa only [v] using uniformFixedBlockHiddenChordVarianceProxy_le_four_div_three x y u hn
  have hadmissible : (1 / 2 : ℝ) * v < 1 := by nlinarith
  have htail := uniformFixedBlockGaussianChordConditionalKernel_lowTail_measureReal_le
    n r hr x y threshold (1 / 2 : ℝ) (by norm_num) u (by simpa only [v] using hadmissible)
  have hbase : 1 / 3 ≤ 1 - (1 / 2 : ℝ) * v := by nlinarith
  have hbase_pos : 0 < 1 - (1 / 2 : ℝ) * v := by linarith
  have hfactor : (Real.sqrt (1 - (1 / 2 : ℝ) * v))⁻¹ ≤
      (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
    apply (inv_le_inv₀ (Real.sqrt_pos.2 hbase_pos)
      (Real.sqrt_pos.2 (by norm_num))).mpr
    exact Real.sqrt_le_sqrt hbase
  have hproduct :
      (∏ _ : Fin r, (Real.sqrt (1 - (1 / 2 : ℝ) * v))⁻¹) ≤
        ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
    apply Finset.prod_le_prod
    · intro i hi
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · intro i hi
      exact hfactor
  calc
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
        {t | t < uniformFixedBlockGaussianChordHighTailLevel r threshold} ≤
        Real.exp (-((1 / 2 : ℝ) * threshold / 2)) *
          ∏ _ : Fin r, (Real.sqrt (1 - (1 / 2 : ℝ) * v))⁻¹ := by
      simpa only [v] using htail
    _ = Real.exp (-threshold / 4) *
        ∏ _ : Fin r, (Real.sqrt (1 - (1 / 2 : ℝ) * v))⁻¹ := by
      congr 1
      congr 1
      ring
    _ ≤ Real.exp (-threshold / 4) *
        ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
      exact mul_le_mul_of_nonneg_left hproduct (Real.exp_pos _).le

end

end MMNNTrain
