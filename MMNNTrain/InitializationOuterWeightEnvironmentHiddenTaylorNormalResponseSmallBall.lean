import MMNNTrain.GaussianFiveCovarianceSmallBall
import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponse

/-!
Conditional five-coordinate small-ball handoff for the phase-exposed initial
hidden-Taylor normal response.  The covariance diagonalization and variance
margin remain explicit hypotheses.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- Given diagonal covariance and a coordinate variance floor, the actual
five-coordinate phase-exposed normal response obeys the Gaussian box estimate. -/
theorem normalResponse_finFive_abs_le
    (n r M : ℕ) (d : Fin 5 → Fin n → ℝ) (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) {s t : ℝ}
    (hs : 0 < s)
    (hcovariance : ∀ i j : Fin 5, i ≠ j →
      cov[(fun x : Fin 5 → ℝ ↦ x i), (fun x : Fin 5 → ℝ ↦ x j);
        initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
          n r M 5 d u ep] = 0)
    (hvariance : ∀ i : Fin 5,
      s ^ 2 ≤ Var[(fun x : Fin 5 → ℝ ↦ x i);
        initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
          n r M 5 d u ep]) :
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
      n r M 5 d u ep {x | ∀ i, |x i| ≤ t} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  simpa only using
    measure_finFive_abs_le_of_joint_hasGaussianLaw_of_covariance_eq_zero_of_sq_le_variance
      (X := fun i (x : Fin 5 → ℝ) ↦ x i)
      (by
        rw [show (fun x : Fin 5 → ℝ ↦ fun i ↦ x i) = id by
          funext x
          rfl]
        exact
          initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
          n r M 5 d u ep)
      hcovariance hs hvariance

end

end MMNNTrain
