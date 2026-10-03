import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovariance

/-!
Operator facts for the standardized frozen cosine covariance.

This finite-rank covariance is positive and self-adjoint.  These exact facts
are the deterministic prerequisites for the existing nearby-vector and net
lower-form lemmas; they do not provide an operator norm or a lower margin.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The standardized frozen cosine covariance has nonnegative quadratic form. -/
theorem frozenStandardizedCosineCovariance_quadratic_nonneg
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (xi : Fin n → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    0 ≤ inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A xi f)
      f := by
  simpa [outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance,
    smul_apply, inner_smul_left] using
    mul_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)
      (finiteRankL2EnergyOperator_quadratic_nonneg normalizedIntervalMeasure
        (fun k ↦ xi k •
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f)

/-- The standardized frozen cosine covariance is self-adjoint. -/
theorem frozenStandardizedCosineCovariance_isSelfAdjoint
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (xi : Fin n → ℝ) :
    IsSelfAdjoint
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance
        n r M e A xi) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  change
    (((n : ℝ)⁻¹ • ∑ k, InnerProductSpace.rankOne ℝ
      (xi k • outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k)
      (xi k • outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k))
      ).toLinearMap.IsSymmetric
  apply LinearMap.IsSymmetric.smul
  · simp
  rw [ContinuousLinearMap.toLinearMap_sum]
  apply LinearMap.isSymmetric_sum
  intro k _
  exact InnerProductSpace.isSymmetric_rankOne_self _

end

end MMNNTrain
