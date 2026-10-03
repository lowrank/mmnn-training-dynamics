import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordReferenceJointDeterminantTail

/-!
Width calibration of the simultaneous frozen sine--cosine covariance charge.

For a fixed positive entry tolerance, the two `5 x 5` Hoeffding union bounds
decay exponentially in the outer width.  This removes that finite covariance
term from the later joint determinant budget; the Gaussian-chord reference
charge remains separate.
-/

namespace MMNNTrain

open Filter Topology
open scoped ENNReal NNReal

noncomputable section

/-- The variance proxy in the five-test covariance tail has the expected
`4 / n` normalization after summing over the outer rows. -/
theorem sum_frozenFiveCovariance_subgaussianVariance_eq
    {n : ℕ} (hn : n ≠ 0) :
    ((∑ _k : Fin n,
      boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * (1 : ℝ)) ^ 2) : ℝ≥0) : ℝ) =
      4 / (n : ℝ) := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [Finset.card_univ, Fintype.card_fin]
  rw [show (2 * (1 : ℝ)) ^ 2 = 4 by norm_num]
  simp only [sub_zero]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hnpos.le) (by norm_num))]
  field_simp
  ring

/-- The named simultaneous covariance failure charge is exactly two copies
of the `25`-entry Hoeffding charge. -/
theorem initializationFrozenHiddenTaylorSineCosineCovarianceFailureCharge_eq
    {n : ℕ} (hn : n ≠ 0) (epsilon : ℝ) :
    initializationFrozenHiddenTaylorSineCosineCovarianceFailureCharge n epsilon =
      ENNReal.ofReal (200 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) := by
  have hvariance := sum_frozenFiveCovariance_subgaussianVariance_eq hn
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold initializationFrozenHiddenTaylorSineCosineCovarianceFailureCharge
  rw [hvariance]
  have hexponent :
      -(2 * epsilon) ^ 2 / (2 * (4 / (n : ℝ))) = -(epsilon ^ 2 * (n : ℝ) / 2) := by
    field_simp
    ring
  rw [hexponent]
  have hsum :
      (∑ _ij : Fin 5 × Fin 5, 4 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) =
        100 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    norm_num [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hsum]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- At every fixed positive covariance tolerance, the finite five-test
covariance failure charge tends to zero with width. -/
theorem tendsto_initializationFrozenHiddenTaylorSineCosineCovarianceFailureCharge
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Tendsto (fun n : ℕ ↦
      initializationFrozenHiddenTaylorSineCosineCovarianceFailureCharge (n + 1) epsilon)
      atTop (nhds (0 : ℝ≥0∞)) := by
  let a : ℝ := epsilon ^ 2 / 2
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hlinear : Tendsto (fun n : ℕ ↦ a * ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop ha
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(a * ((n + 1 : ℕ) : ℝ))))
      atTop (nhds 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear
  have hreal : Tendsto (fun n : ℕ ↦
      200 * Real.exp (-(epsilon ^ 2 * ((n + 1 : ℕ) : ℝ) / 2))) atTop (nhds 0) := by
    have hscale := (tendsto_const_nhds.mul hexp : Tendsto (fun n : ℕ ↦
      (200 : ℝ) * Real.exp (-(a * ((n + 1 : ℕ) : ℝ)))) atTop (nhds ((200 : ℝ) * 0)))
    convert hscale using 1
    · funext n
      dsimp only [a]
      congr 2
      ring
    · norm_num
  have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (200 * Real.exp (-(epsilon ^ 2 * ((n + 1 : ℕ) : ℝ) / 2))))
      atTop (nhds (0 : ℝ≥0∞)) := by
    change Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦
      200 * Real.exp (-(epsilon ^ 2 * ((n + 1 : ℕ) : ℝ) / 2)))
      atTop (nhds (0 : ℝ≥0∞))
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  convert hofReal using 1
  funext n
  rw [initializationFrozenHiddenTaylorSineCosineCovarianceFailureCharge_eq (by omega)]

end

end MMNNTrain
