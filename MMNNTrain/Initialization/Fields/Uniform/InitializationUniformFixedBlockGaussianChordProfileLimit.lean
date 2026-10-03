import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordProfileMean

/-!
The elementary exponential limit in the diagonal Gaussian-chord profile.

This file isolates the only scalar asymptotic after exact variance
normalization.  It reuses Mathlib's standard exponential limit rather than
reproving a logarithmic estimate.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The inverse diagonal product in the normalized Gaussian chord converges
to its exponential limit. -/
theorem tendsto_diagonalGaussianChordInverseProduct (q : ℝ) :
    Tendsto (fun t : ℕ ↦
      (1 + q / (9 * (t : ℝ)))⁻¹ ^ t) atTop (𝓝 (Real.exp (-q / 9))) := by
  have hbase : Tendsto (fun t : ℕ ↦
      (1 + (q / 9) / (t : ℝ)) ^ t) atTop (𝓝 (Real.exp (q / 9))) :=
    Real.tendsto_one_add_div_pow_exp (q / 9)
  have hrewrite : (fun t : ℕ ↦
      (1 + (q / 9) / (t : ℝ)) ^ t) =ᶠ[atTop]
      fun t ↦ (1 + q / (9 * (t : ℝ))) ^ t := by
    filter_upwards [eventually_ne_atTop 0] with t ht
    have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    congr 2
    field_simp [htReal]
  have hpower : Tendsto (fun t : ℕ ↦
      (1 + q / (9 * (t : ℝ))) ^ t) atTop (𝓝 (Real.exp (q / 9))) :=
    hbase.congr' hrewrite
  have hinverse := hpower.inv₀ (Real.exp_ne_zero _)
  convert hinverse using 1
  · funext t
    rw [inv_pow]
  · rw [show -q / 9 = -(q / 9) by ring, Real.exp_neg]

/-- The square of the normalized diagonal Gaussian product has the matching
exponential limit, with the literal covariance factor `1 / 4`. -/
theorem tendsto_diagonalGaussianChordInverseProduct_sq_div_four (q : ℝ) :
    Tendsto (fun t : ℕ ↦
      (1 + q / (9 * (t : ℝ)))⁻¹ ^ t / 4) atTop
      (𝓝 (Real.exp (-q / 9) / 4)) := by
  exact (tendsto_diagonalGaussianChordInverseProduct q).div_const 4

/-- Taking the nonnegative square root of the inverse product gives the
Gaussian product itself. -/
theorem tendsto_diagonalGaussianChordSqrtInverseProduct {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun t : ℕ ↦
      (Real.sqrt (1 + q / (9 * (t : ℝ))))⁻¹ ^ t / 2) atTop
      (𝓝 (Real.exp (-q / 18) / 2)) := by
  have hbase_nonneg (t : ℕ) : 0 ≤ 1 + q / (9 * (t : ℝ)) := by
    have hquot : 0 ≤ q / (9 * (t : ℝ)) := by positivity
    linarith
  have hsqrt (t : ℕ) :
      (Real.sqrt (1 + q / (9 * (t : ℝ))))⁻¹ ^ t =
        Real.sqrt ((1 + q / (9 * (t : ℝ)))⁻¹ ^ t) := by
    symm
    calc
      Real.sqrt ((1 + q / (9 * (t : ℝ)))⁻¹ ^ t) =
          Real.sqrt (∏ _ : Fin t, (1 + q / (9 * (t : ℝ)))⁻¹) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ _ : Fin t, Real.sqrt ((1 + q / (9 * (t : ℝ)))⁻¹) :=
        Real.sqrt_prod Finset.univ (fun _ _ ↦ inv_nonneg.mpr (hbase_nonneg t))
      _ = (Real.sqrt (1 + q / (9 * (t : ℝ))))⁻¹ ^ t := by
        simp only [Real.sqrt_inv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (fun t : ℕ ↦
      (Real.sqrt (1 + q / (9 * (t : ℝ))))⁻¹ ^ t / 2) =
      (fun t : ℕ ↦ Real.sqrt ((1 + q / (9 * (t : ℝ)))⁻¹ ^ t) / 2) by
        funext t
        rw [hsqrt t]]
  convert (tendsto_diagonalGaussianChordInverseProduct q).sqrt.div_const 2 using 1
  congr 2
  rw [← Real.exp_half (-q / 9)]
  congr 1
  ring

/-- The exact diagonal profile factor at its finite mean has the limiting
Gaussian chord value. -/
theorem tendsto_initializationUniformFixedBlockGaussianChordProfileFactor_profileMean
    (x y : ℝ) :
    Tendsto (fun t : ℕ ↦
      initializationUniformFixedBlockGaussianChordProfileFactor t t
        (initializationUniformFixedBlockHiddenChordProfileMean t t x y)) atTop
      (𝓝 (Real.exp (-uniformSineChordSqMean x y / 18) / 2)) := by
  let q : ℝ := uniformSineChordSqMean x y
  have hq : 0 ≤ q := uniformSineChordSqMean_nonneg x y
  have hfactor : (fun t : ℕ ↦
      initializationUniformFixedBlockGaussianChordProfileFactor t t
        (initializationUniformFixedBlockHiddenChordProfileMean t t x y)) =ᶠ[atTop]
      fun t ↦ (Real.sqrt (1 + q / (9 * (t : ℝ))))⁻¹ ^ t / 2 := by
    filter_upwards [eventually_ne_atTop 0] with t ht
    simpa only [q] using
      initializationUniformFixedBlockGaussianChordProfileFactor_profileMean_eq ht x y
  exact (tendsto_diagonalGaussianChordSqrtInverseProduct hq).congr' hfactor.symm

end

end MMNNTrain
