import MMNNTrain.InitializationConstantModeTargetProjectionTail
import MMNNTrain.InitializationTargetProjectionSourceExact

/-!
The constant-mode covariance tail expressed at the exact source-output interface.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- For a constant target, raw covariance failure is charged by the scalar tail
and the exact off-target standardized source-output failure. -/
theorem exists_measureReal_constantModeRawCovarianceBadEvent_le_sourceOutputTargetProjection
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (henergy : target.centeredTargetL2Energy = 0) (a threshold : ℝ) :
    ∃ N : ℕ, ∃ tau epsilon lambda : ℝ,
      0 < N ∧ 0 ≤ tau ∧ 0 < epsilon ∧ 0 < lambda ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationConstantModeRawCovarianceBadEvent target n r a lambda) ≤
        (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
          Real.exp (-threshold / 4) *
            ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
          Real.exp (-epsilon ^ 2 /
            (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (initialSourceOutputTargetProjectionRelativeEvent target (n := n) (r := r)
              (constantModeTargetProjectionError lambda))ᶜ := by
  obtain ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, htail⟩ :=
    exists_measureReal_constantModeRawCovarianceBadEvent_le_targetProjection
      target hn hr henergy a threshold
  refine ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, ?_⟩
  have heq :=
    target.initialTargetProjectionRelativeResidualEvent_eq_sourceOutputTargetProjectionRelativeEvent
      (r := r) hn (constantModeTargetProjectionError lambda)
  rw [heq] at htail
  exact htail

end RealTrigPolynomial

end

end MMNNTrain
