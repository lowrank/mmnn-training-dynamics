import MMNNTrain.InitializationConstantModeDirectTailPositiveLevel

/-!
The positive-level lower-tail form of the scalar constant covariance bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Some compactified mesh and row-energy cutoff give a strictly positive
constant-covariance floor with the direct scalar tail charge. -/
theorem exists_measureReal_constantCovarianceLowerTail_le_positiveLevel
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (threshold : ℝ) :
    ∃ N : ℕ, ∃ tau epsilon lambda : ℝ, 0 < N ∧ 0 ≤ tau ∧ 0 < epsilon ∧ 0 < lambda ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
            (n : ℝ) * lambda} ≤
        (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
          Real.exp (-threshold / 4) *
            ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
          Real.exp (-epsilon ^ 2 /
            (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  obtain ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, hidentity⟩ :=
    exists_constantCovarianceDirectTail_positiveParameters hn hr threshold
  refine ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, ?_⟩
  have htail := measureReal_constantCovarianceLowerTail_le
    hn hr hN threshold tau epsilon htau hepsilon.le
  rw [← hidentity] at htail
  exact htail

end

end MMNNTrain
