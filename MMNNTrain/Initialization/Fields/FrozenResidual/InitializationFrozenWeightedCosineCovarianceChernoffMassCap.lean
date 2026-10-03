import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovariance
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeQuadraticChernoffMassCap

/-!
An energy-and-cap Chernoff tail for one frozen cosine covariance direction.

Total squared overlap energy and a coordinate cap supply the support count
needed by the amplitude lower-tail bound.  This remains a fixed-direction
statement and does not establish either deterministic input for MMNN.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A lower total squared overlap energy and an upper coordinate cap yield a
fixed-direction lower tail for the frozen standardized cosine covariance. -/
theorem initialization_frozenCosineCovariance_quadratic_chernoff_of_sum_lower_of_upper
    (n r M m : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (threshold c lower upper mass : ℝ) (hc : 0 ≤ c) (hlower : 0 ≤ lower)
    (hupper : 0 ≤ upper)
    (hweight_upper : ∀ k,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 ≤
        upper)
    (hmass : mass ≤ ∑ k,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2)
    (hseparation : (m : ℝ) * upper + (n : ℝ) * lower < mass) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (n : ℝ) * inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ m := by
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
  apply
    initialization_standardizedOutputAmplitude_weighted_sq_measureReal_le_chernoff_of_sum_lower_of_upper
  exact hn
  exact hc
  exact hlower
  exact hupper
  exact hweight
  simpa only [weight] using hweight_upper
  simpa only [weight] using hmass
  exact hseparation

end

end MMNNTrain
