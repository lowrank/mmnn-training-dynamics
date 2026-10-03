import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordQuadraticProfileLowerBound
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorUnconditionalTail

/-!
An initial population covariance lower bound obtained from the fixed-block
quadratic profile and the almost-everywhere unit-frequency support.  The
bound is deliberately coarse: it gives no shell, ridge, empirical, or
adaptive-dynamics conclusion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- At initialization, the same-row outer-feature population covariance is
bounded below by the constant finite product supplied by unit-frequency
hidden-chord control. -/
theorem initialization_outerFeature_sameRow_population_covariance_ge_fixedBlock_quadraticBound
    {n r : ℕ} (k : Fin n) (x y : ℝ) :
    (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
      (Real.toNNReal ((trainableVariance n : ℝ) * (n : ℝ) * (x - y) ^ 2) : ℝ)))⁻¹) / 2 ≤
      ∫ z, outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x *
        outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  rw [initialization_outerFeature_sameRow_population_covariance_fixedBlock_quadraticProfile]
  let ν : Measure (UniformFixedBlock n) :=
    Measure.map (initializationUniformFixedBlock n r)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
  let q : ℝ := ∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
    (Real.toNNReal ((trainableVariance n : ℝ) * (n : ℝ) * (x - y) ^ 2) : ℝ)))⁻¹
  let p : UniformFixedBlock n → ℝ := fun u =>
    (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
      (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
        (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2) : ℝ)))⁻¹) / 2
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map
      (measurable_initializationUniformFixedBlock n r).aemeasurable
  have hp_meas : Measurable p := by
    dsimp [p]
    unfold uniformFixedBlockHiddenChordCoefficient
    fun_prop
  have hfactor_nonneg (u : UniformFixedBlock n) :
      0 ≤ (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
        (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2) : ℝ)))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hfactor_le_one (u : UniformFixedBlock n) :
      (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
        (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2) : ℝ)))⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (Real.sqrt_pos.2 (by positivity))).mpr
    rw [Real.one_le_sqrt]
    exact le_add_of_nonneg_right (mul_nonneg NNReal.zero_le_coe NNReal.zero_le_coe)
  have hp_nonneg (u : UniformFixedBlock n) : 0 ≤ p u := by
    dsimp [p]
    exact div_nonneg (Finset.prod_nonneg fun i hi ↦ hfactor_nonneg u) (by norm_num)
  have hp_le_half (u : UniformFixedBlock n) : p u ≤ 1 / 2 := by
    dsimp [p]
    exact div_le_div_of_nonneg_right
      (Finset.prod_le_one (fun i hi ↦ hfactor_nonneg u) (fun i hi ↦ hfactor_le_one u))
      (by norm_num)
  have hp_int : Integrable p ν := by
    apply Integrable.of_mem_Icc 0 (1 / 2) hp_meas.aemeasurable
    filter_upwards with u
    exact ⟨hp_nonneg u, hp_le_half u⟩
  have hunit : ∀ᵐ u ∂ν, u ∈ uniformFixedBlockInnerFrequencyUnitEvent n := by
    apply (ae_map_iff (measurable_initializationUniformFixedBlock n r).aemeasurable
      (measurableSet_uniformFixedBlockInnerFrequencyUnitEvent n)).mpr
    exact ae_mem_initializationUniformFixedBlockInnerFrequencyUnitEvent n r
  have hcompare : (fun _ : UniformFixedBlock n ↦ q / 2) ≤ᵐ[ν] p := by
    filter_upwards [hunit] with u hu
    dsimp [p, q]
    exact div_le_div_of_nonneg_right
      (uniformFixedBlockHiddenCoordinateChordVector_quadraticProfile_product_lowerBound
        x y (outerWeightVariance r : ℝ) NNReal.zero_le_coe u
        (by simpa [uniformFixedBlockInnerFrequencyUnitEvent] using hu))
      (by norm_num)
  have hmono := integral_mono_ae (integrable_const (q / 2)) hp_int hcompare
  change q / 2 ≤ ∫ u, p u ∂ν
  simpa using hmono

end

end MMNNTrain
