import MMNNTrain.InitializationConstantModeRawResidualTail
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The success-probability form of the rank-one constant covariance ledger.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The complement of the raw covariance bad event has the direct scalar-tail
lower probability, less only the named relative-residual charge. -/
theorem exists_measureReal_constantModeRawCovarianceGoodEvent_lower
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (a threshold : ℝ) :
    ∃ N : ℕ, ∃ tau epsilon lambda : ℝ,
      0 < N ∧ 0 ≤ tau ∧ 0 < epsilon ∧ 0 < lambda ∧
      1 - ((∑ _x ∈ compactifiedChordSourceGrid N,
          ∑ _y : compactifiedChordSourceGrid N,
          Real.exp (-threshold / 4) *
            ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
          Real.exp (-epsilon ^ 2 /
            (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (initializationConstantModeRelativeResidualBadEvent target n r a lambda)) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationConstantModeRawCovarianceBadEvent target n r a lambda)ᶜ := by
  obtain ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, htail⟩ :=
    exists_measureReal_constantModeRawCovarianceBadEvent_le target hn hr a threshold
  refine ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, ?_⟩
  let bad := initializationConstantModeRawCovarianceBadEvent target n r a lambda
  have huniv : (1 : ℝ) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        Set.univ := by
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, le_refl]
  have htail' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real bad ≤
      (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
        Real.exp (-threshold / 4) * ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationConstantModeRelativeResidualBadEvent target n r a lambda) := by
    simpa only [bad] using htail
  have hcomplement := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    Set.univ bad huniv htail'
  simpa only [bad, Set.univ_inter] using hcomplement

end

end MMNNTrain
