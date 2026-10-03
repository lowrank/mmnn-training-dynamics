import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEvent

/-!
An explicit probability calibration for the complete full-entry factorial
hidden-analytic event.  This only combines the already-proved finite
full-entry Gaussian union bound with the summable all-order Cauchy tail; it
makes no adaptive, trajectory, or independence assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The charged finite-coordinate Gaussian failure budget for full entry. -/
def fullEntryGaussianFailureBudget (n r : ℕ) (B A W H : ℝ) : ℝ :=
  ((2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
      ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
    ∑ _k : Fin n, ∑ _i : Fin r,
      2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
  (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
    (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
      ∑ _i : Fin r, ∑ _j : Fin n,
        2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))))

/-- The explicit finite-coordinate calibration for the full-entry event. -/
theorem initialization_fullEntry_measure_lower_bound_calibrated
    (n r : ℕ) {B A W H : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    1 - fullEntryGaussianFailureBudget n r B A W H ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H) := by
  simpa only [fullEntryGaussianFailureBudget] using
    (initialization_fullEntry_measure_lower_bound n r hB hA hW hH)

/-- The complete hidden-analytic event has the full-entry Gaussian failure
budget plus the explicit all-positive-order factorial Cauchy tail budget.
No independence between these failures is assumed. -/
theorem initialization_fullEntryFactorialCauchyHiddenGoodEvent_measure_lower_calibrated
    (n r : ℕ) (B A W H : ℝ) (hn : n ≠ 0)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      (∑' p : Fin r × {m : ℕ // 0 < m},
        factorialCauchyThresholdTail p.2).toReal) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) := by
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m},
          factorialCauchyThresholdTail p.2).toReal) =
        (1 - fullEntryGaussianFailureBudget n r B A W H) -
          (∑' p : Fin r × {m : ℕ // 0 < m},
            factorialCauchyThresholdTail p.2).toReal := by ring
    _ ≤ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) :=
      initialization_fullEntryFactorialCauchyHiddenGoodEvent_measure_lower
        n r B A W H (1 - fullEntryGaussianFailureBudget n r B A W H) hn
        (initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH)

end

end MMNNTrain
