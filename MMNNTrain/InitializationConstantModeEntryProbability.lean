import MMNNTrain.InitializationConstantModeEntryEvent
import MMNNTrain.InitializationConstantModeSourceOutputTail
import MMNNTrain.InitializationFullEntryFactorialProbabilityCalibration
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The probability ledger for the common constant-mode entry event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Full entry and the exact constant source-output covariance ledger have one
common lower probability, with no independence assumption. -/
theorem exists_measureReal_initializationConstantModeEntryEvent_lower_sourceOutput
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : n ≠ 0) (hr : 0 < r) (henergy : target.centeredTargetL2Energy = 0)
    (a threshold : ℝ) :
    ∃ N : ℕ, ∃ tau epsilon lambda : ℝ,
      0 < N ∧ 0 ≤ tau ∧ 0 < epsilon ∧ 0 < lambda ∧
      1 - (fullEntryGaussianFailureBudget n r B A W H +
        (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
          Real.exp (-threshold / 4) *
            ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
          Real.exp (-epsilon ^ 2 /
            (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (initialSourceOutputTargetProjectionRelativeEvent target (n := n) (r := r)
              (constantModeTargetProjectionError lambda))ᶜ) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationConstantModeEntryEvent target B A W H a lambda) := by
  obtain ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, htail⟩ :=
    exists_measureReal_constantModeRawCovarianceBadEvent_le_sourceOutputTargetProjection
      target hn hr henergy a threshold
  refine ⟨N, tau, epsilon, lambda, hN, htau, hepsilon, hlambda, ?_⟩
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let bad := initializationConstantModeRawCovarianceBadEvent target n r a lambda
  have hentry : 1 - fullEntryGaussianFailureBudget n r B A W H ≤
      μ.real (fullEntryEvent n r B A W H) := by
    simpa only [μ] using
      initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH
  have htail' : μ.real bad ≤
      (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
        Real.exp (-threshold / 4) *
          ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        μ.real (initialSourceOutputTargetProjectionRelativeEvent target (n := n) (r := r)
          (constantModeTargetProjectionError lambda))ᶜ := by
    simpa only [μ, bad] using htail
  have hinter := measureReal_inter_compl_lower_of_measure_le μ
    (fullEntryEvent n r B A W H) bad hentry htail'
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
          Real.exp (-threshold / 4) *
            ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
          Real.exp (-epsilon ^ 2 /
            (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          μ.real (initialSourceOutputTargetProjectionRelativeEvent target (n := n) (r := r)
            (constantModeTargetProjectionError lambda))ᶜ) =
        (1 - fullEntryGaussianFailureBudget n r B A W H) -
          ((∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
            Real.exp (-threshold / 4) *
              ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
            Real.exp (-epsilon ^ 2 /
              (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
            μ.real (initialSourceOutputTargetProjectionRelativeEvent target (n := n) (r := r)
              (constantModeTargetProjectionError lambda))ᶜ) := by ring
    _ ≤ μ.real (fullEntryEvent n r B A W H ∩ badᶜ) := hinter
    _ = _ := by rfl

end RealTrigPolynomial

end

end MMNNTrain
