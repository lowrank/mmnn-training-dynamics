import MMNNTrain.InitializationConstantModePositiveTail
import MMNNTrain.InitializationConstantModeRawResidualEvents

/-!
The probability ledger for the rank-one constant covariance handoff.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The raw covariance failure has the direct scalar tail charge plus exactly
the named relative-residual charge. -/
theorem exists_measureReal_constantModeRawCovarianceBadEvent_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (a threshold : ℝ) :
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
            (initializationConstantModeRelativeResidualBadEvent target n r a lambda) := by
  obtain ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, htail⟩ :=
    exists_measureReal_constantCovarianceLowerTail_le_positiveLevel hn hr threshold
  refine ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, ?_⟩
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let scalarBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | (n : ℝ) *
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
        (n : ℝ) * lambda}
  let relativeBad : Set (InitializationCoordinate n r → ℝ) :=
    initializationConstantModeRelativeResidualBadEvent target n r a lambda
  have htail' : μ.real scalarBad ≤
      (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
        Real.exp (-threshold / 4) * ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
    simpa only [μ, scalarBad] using htail
  have hcontainment :
      initializationConstantModeRawCovarianceBadEvent target n r a lambda ⊆
        scalarBad ∪ relativeBad := by
    simpa only [scalarBad, relativeBad] using
      initializationConstantModeRawCovarianceBadEvent_subset_scalar_union_relative
        target hn a lambda hlambda
  calc
    μ.real (initializationConstantModeRawCovarianceBadEvent target n r a lambda) ≤
        μ.real (scalarBad ∪ relativeBad) :=
      measureReal_mono hcontainment (measure_ne_top _ _)
    _ ≤ μ.real scalarBad + μ.real relativeBad := measureReal_union_le _ _
    _ ≤ _ := add_le_add htail' (le_refl _)

end

end MMNNTrain
