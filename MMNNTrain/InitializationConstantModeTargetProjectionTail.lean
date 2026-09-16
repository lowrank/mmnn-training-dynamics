import MMNNTrain.InitializationConstantModePositiveTail
import MMNNTrain.InitializationConstantModeTargetProjectionEvent

/-!
The constant-mode raw covariance tail charged by target-projection failure.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- In the constant-target case, the raw covariance failure pays the scalar
tail plus the existing target-projection failure at its canonical tolerance. -/
theorem exists_measureReal_constantModeRawCovarianceBadEvent_le_targetProjection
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
            (initialTargetProjectionRelativeResidualEvent target (n := n) (r := r)
              (constantModeTargetProjectionError lambda))ᶜ := by
  obtain ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, htail⟩ :=
    exists_measureReal_constantCovarianceLowerTail_le_positiveLevel hn hr threshold
  refine ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, ?_⟩
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let scalarBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | (n : ℝ) *
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
        (n : ℝ) * lambda}
  let targetBad := (initialTargetProjectionRelativeResidualEvent target (n := n) (r := r)
    (constantModeTargetProjectionError lambda))ᶜ
  have hcontainment : initializationConstantModeRawCovarianceBadEvent target n r a lambda ⊆
      scalarBad ∪ targetBad := by
    simpa only [scalarBad, targetBad] using
      target.initializationConstantModeRawCovarianceBadEvent_subset_scalar_union_targetProjection
        hn henergy a lambda hlambda
  calc
    μ.real (initializationConstantModeRawCovarianceBadEvent target n r a lambda) ≤
        μ.real (scalarBad ∪ targetBad) := measureReal_mono hcontainment (measure_ne_top _ _)
    _ ≤ μ.real scalarBad + μ.real targetBad := measureReal_union_le _ _
    _ ≤ _ := add_le_add htail (le_refl _)

end RealTrigPolynomial

end

end MMNNTrain
