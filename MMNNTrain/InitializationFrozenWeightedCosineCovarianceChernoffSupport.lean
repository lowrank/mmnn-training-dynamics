import MMNNTrain.InitializationFrozenWeightedCosineCovariance
import MMNNTrain.InitializationStandardizedOutputAmplitudeQuadraticChernoffSupport

/-!
A support-certified lower tail for one frozen cosine covariance direction.

The support floor is explicit deterministic input.  This does not construct a
uniform support certificate or an operator lower bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- If a fixed covariance direction has a specified family of cosine-feature
overlaps bounded below in square, its standardized covariance quadratic form
has the corresponding explicit lower-tail bound. -/
theorem initialization_frozenCosineCovariance_quadratic_chernoff_of_support_lower
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (threshold c lower : ℝ) (support : Finset (Fin n)) (hc : 0 ≤ c)
    (hlower_nonneg : 0 ≤ lower)
    (hsupport_lower : ∀ k ∈ support, lower ≤
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (n : ℝ) * inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ support.card := by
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
  exact initialization_standardizedOutputAmplitude_weighted_sq_measureReal_le_chernoff_of_support_lower
    n r hn weight threshold c lower support hc hlower_nonneg hweight (by
      intro k hk
      exact hsupport_lower k hk)

end

end MMNNTrain
