import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordEnergyBound

/-!
A pointwise lower bound for the finite product in the fixed-block hidden
quadratic profile.  This uses only the deterministic unit-frequency chord
bound; it contains no integration, covariance, shell, empirical, or
adaptive-dynamics assertion.
-/

namespace MMNNTrain

open scoped NNReal

noncomputable section

/-- The fixed-block quadratic-profile product is bounded below by the product
obtained from the deterministic unit-frequency chord-energy bound. -/
theorem uniformFixedBlockHiddenCoordinateChordVector_quadraticProfile_product_lowerBound
    {n r : ℕ} (x y c : ℝ) (hc : 0 ≤ c) (u : UniformFixedBlock n)
    (hfrequency : ∀ j, |u.1 j| ≤ 1) :
    (∏ _ : Fin r, (Real.sqrt (1 + c *
      (Real.toNNReal ((trainableVariance n : ℝ) * (n : ℝ) * (x - y) ^ 2) : ℝ)))⁻¹) ≤
      ∏ _ : Fin r, (Real.sqrt (1 + c *
        (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2) : ℝ)))⁻¹ := by
  let energy : ℝ := ∑ j, (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2
  let bound : ℝ := (n : ℝ) * (x - y) ^ 2
  have henergy : energy ≤ bound := by
    simpa only [energy, bound] using
      sum_sq_uniformFixedBlockHiddenChordCoefficient_le x y u hfrequency
  have henergy_nonneg : 0 ≤ energy := by
    dsimp [energy]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hbound_nonneg : 0 ≤ bound := by
    dsimp [bound]
    positivity
  have hvariance_energy_nonneg : 0 ≤ (trainableVariance n : ℝ) * energy :=
    mul_nonneg NNReal.zero_le_coe henergy_nonneg
  have hvariance_bound_nonneg : 0 ≤ (trainableVariance n : ℝ) * bound :=
    mul_nonneg NNReal.zero_le_coe hbound_nonneg
  have hvariance_energy_le : (trainableVariance n : ℝ) * energy ≤
      (trainableVariance n : ℝ) * bound :=
    mul_le_mul_of_nonneg_left henergy NNReal.zero_le_coe
  have hbase_energy_pos : 0 < 1 + c * ((trainableVariance n : ℝ) * energy) := by
    have hnonneg : 0 ≤ c * ((trainableVariance n : ℝ) * energy) :=
      mul_nonneg hc hvariance_energy_nonneg
    linarith
  have hbase_bound_pos : 0 < 1 + c * ((trainableVariance n : ℝ) * bound) := by
    have hnonneg : 0 ≤ c * ((trainableVariance n : ℝ) * bound) :=
      mul_nonneg hc hvariance_bound_nonneg
    linarith
  have hproduct :
      (∏ _ : Fin r, (Real.sqrt (1 + c *
        (Real.toNNReal ((trainableVariance n : ℝ) * bound) : ℝ)))⁻¹) ≤
        ∏ _ : Fin r, (Real.sqrt (1 + c *
          (Real.toNNReal ((trainableVariance n : ℝ) * energy) : ℝ)))⁻¹ := by
    rw [Real.coe_toNNReal _ hvariance_bound_nonneg,
      Real.coe_toNNReal _ hvariance_energy_nonneg]
    apply Finset.prod_le_prod
    · intro i hi
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · intro i hi
      apply (inv_le_inv₀ (Real.sqrt_pos.2 hbase_bound_pos)
        (Real.sqrt_pos.2 hbase_energy_pos)).mpr
      apply Real.sqrt_le_sqrt
      simpa [add_comm] using
        add_le_add_left (mul_le_mul_of_nonneg_left hvariance_energy_le hc) 1
  simpa only [energy, bound, mul_assoc] using hproduct

end

end MMNNTrain
