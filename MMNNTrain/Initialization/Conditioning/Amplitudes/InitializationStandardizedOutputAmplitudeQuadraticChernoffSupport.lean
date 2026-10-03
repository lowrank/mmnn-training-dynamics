import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeQuadraticChernoff

/-!
Support-size simplification of the standardized output-amplitude quadratic Chernoff bound.

A cardinality assertion alone cannot improve the product bound: its weights could all vanish.
The useful deterministic datum is a set of coordinates with a common lower weight.  Coordinates
outside that set only make the product smaller.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The Gaussian quadratic Laplace product is bounded by the contribution of any finite family
of coordinates with a common lower weight.  No upper weight cap is needed for this direction. -/
theorem initialization_standardizedOutputAmplitude_quadratic_laplaceProduct_le_of_support_lower
    (n : ℕ) (weight : Fin n → ℝ) (c lower : ℝ) (support : Finset (Fin n)) (hc : 0 ≤ c)
    (hlower_nonneg : 0 ≤ lower) (hweight : ∀ k, 0 ≤ weight k)
    (hsupport_lower : ∀ k ∈ support, lower ≤ weight k) :
    ∏ k, (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹ ≤
      (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ support.card := by
  let factor : Fin n → ℝ := fun k ↦
    (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹
  let lowerFactor : ℝ := (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹
  have hfactor_nonneg (k : Fin n) : 0 ≤ factor k := by
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hfactor_le_one (k : Fin n) : factor k ≤ 1 := by
    have hterm : 0 ≤ c * weight k * (1 / 3 : ℝ) :=
      mul_nonneg (mul_nonneg hc (hweight k)) (by norm_num)
    apply (inv_le_one₀ (Real.sqrt_pos.2 (by linarith))).2
    rw [Real.one_le_sqrt]
    linarith
  have hfactor_le_lowerFactor (k : Fin n) (hk : k ∈ support) : factor k ≤ lowerFactor := by
    have hlower_term : 0 ≤ c * lower * (1 / 3 : ℝ) :=
      mul_nonneg (mul_nonneg hc hlower_nonneg) (by norm_num)
    apply inv_anti₀ (Real.sqrt_pos.2 (by linarith))
    apply Real.sqrt_le_sqrt
    have hsub : 0 ≤ weight k - lower := sub_nonneg.mpr (hsupport_lower k hk)
    nlinarith [mul_nonneg hc hsub]
  calc
    ∏ k, factor k ≤ ∏ k ∈ support, factor k :=
      Finset.prod_le_prod_of_subset_of_le_one (by simp) (fun k _ ↦ hfactor_nonneg k)
        (fun k _ _ ↦ hfactor_le_one k)
    _ ≤ ∏ _k ∈ support, lowerFactor :=
      Finset.prod_le_prod (fun k _ ↦ hfactor_nonneg k)
        (fun k hk ↦ hfactor_le_lowerFactor k hk)
    _ = lowerFactor ^ support.card := Finset.prod_const _

/-- A nonnegative weighted amplitude quadratic form has a concrete Chernoff lower tail whenever
a specified support carries a common deterministic lower weight.  This is a scalar statement;
it supplies neither covariance operator concentration nor a net argument. -/
theorem
    initialization_standardizedOutputAmplitude_weighted_sq_measureReal_le_chernoff_of_support_lower
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) (threshold c lower : ℝ)
    (support : Finset (Fin n)) (hc : 0 ≤ c) (hlower_nonneg : 0 ≤ lower)
    (hweight : ∀ k, 0 ≤ weight k) (hsupport_lower : ∀ k ∈ support, lower ≤ weight k) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | ∑ k, weight k *
        initializationStandardizedOutputAmplitudeVector n r z k ^ 2 ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ support.card := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | ∑ k, weight k *
          initializationStandardizedOutputAmplitudeVector n r z k ^ 2 ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        ∏ k, (Real.sqrt (1 + c * weight k * (1 / 3 : ℝ)))⁻¹ :=
      initialization_standardizedOutputAmplitude_weighted_sq_measureReal_le_chernoff
        n r hn weight threshold c hc hweight
    _ ≤ Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ support.card :=
      mul_le_mul_of_nonneg_left
        (initialization_standardizedOutputAmplitude_quadratic_laplaceProduct_le_of_support_lower
          n weight c lower support hc hlower_nonneg hweight hsupport_lower)
        (Real.exp_pos _).le

end

end MMNNTrain
