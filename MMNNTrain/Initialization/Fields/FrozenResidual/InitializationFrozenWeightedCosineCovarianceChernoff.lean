import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovariance
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeQuadraticChernoff

/-!
A fixed-direction lower tail for the frozen standardized cosine covariance.

This specializes the scalar weighted-square Chernoff estimate to a covariance
quadratic form.  It is not an operator concentration or a uniform-net result.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- At one fixed `L²` direction, the standardized frozen cosine covariance has the exact
Chernoff lower tail obtained by weighting each amplitude square with the squared feature overlap.
The statement contains no uniformity over directions. -/
theorem
    initialization_frozenHiddenTaylor_standardizedCosineCovariance_quadratic_measureReal_le_chernoff
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure) (threshold c : ℝ)
    (hc : 0 ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (n : ℝ) * inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f ≤ threshold} ≤
      Real.exp (c * threshold / 2) * ∏ k,
        (Real.sqrt (1 + c *
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 *
          (1 / 3 : ℝ)))⁻¹ := by
  let weight : Fin n → ℝ := fun k ↦
    (inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2
  have hweight : ∀ k, 0 ≤ weight k := fun k ↦ sq_nonneg _
  have hn_real : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  have hquadratic (z : InitializationCoordinate n r → ℝ) :
      (n : ℝ) * inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f =
        ∑ k, weight k * initializationStandardizedOutputAmplitudeVector n r z k ^ 2 := by
    rw [inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance_apply]
    dsimp [weight]
    rw [← mul_assoc, mul_inv_cancel₀ hn_real, one_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hevent :
      {z | (n : ℝ) * inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f ≤ threshold} =
        {z | ∑ k, weight k *
          initializationStandardizedOutputAmplitudeVector n r z k ^ 2 ≤ threshold} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [hquadratic]
  rw [hevent]
  exact initialization_standardizedOutputAmplitude_weighted_sq_measureReal_le_chernoff
    n r hn weight threshold c hc hweight

end

end MMNNTrain
