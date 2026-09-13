import MMNNTrain.InitializationFrozenHiddenTaylorParametricNormalFamilyKernel
import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseExplicitSmallBall

/-!
Five-coordinate small-ball transport for the dynamic phase-dependent frozen
normal family.  The result consumes explicit deterministic covariance factors;
it supplies neither those factors nor a comparison to the nonlinear score.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The dynamic frozen five-response fiber obeys the existing normal-response
box bound whenever its displayed frozen coefficient and projected-test factors
satisfy the supplied diagonal and off-diagonal certificates. -/
theorem initializationFrozenHiddenTaylorParametricNormalFamily_finFive_abs_le_of_explicit_factors
    (n r M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin 5 → Fin r → ℝ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {s t : ℝ} (hs : 0 < s)
    (hoffDiagonal : ∀ i j : Fin 5, i ≠ j →
      (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target (v i) k *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v j) k) = 0 ∨
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) = 0)
    (hdiagonal : ∀ i : Fin 5,
      s ^ 2 ≤ (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v i) k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2) :
    (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 htarget hv u)).snd) ep {x | ∀ i, |x i| ≤ t} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  rw [initializationFrozenHiddenTaylorParametricNormalFamilyKernel_apply n r M 5 htarget hv u ep]
  exact normalResponse_finFive_abs_le_of_explicit_factors n r M
    (fun j k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
      target (v j) k)
    u ep hs hoffDiagonal hdiagonal

end

end MMNNTrain
