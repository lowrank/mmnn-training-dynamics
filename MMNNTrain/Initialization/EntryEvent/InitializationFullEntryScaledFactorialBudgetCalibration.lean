import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialCauchyHiddenGoodEventFailure

/-!
Canonical `q / 8` calibration of the rescaled factorial-Cauchy good event.

The initialization probability ledger uses eighths of a failure budget `q`.
For a nonempty hidden layer and `q ≤ 1`, this automatically lies in the
nontrivial range required by the all-order factorial calibration.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- An eighth of a unit failure budget is admissible for every nonempty hidden layer. -/
theorem eighthFailureBudget_le_twenty_mul_hiddenWidth
    {r : ℕ} (hr : r ≠ 0) {q : ℝ} (hq : q ≤ 1) :
    q / 8 ≤ 20 * (r : ℝ) := by
  have hr_one : 1 ≤ (r : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  nlinarith

/-- With the canonical `q / 8` allocation, the full-entry factorial-good
complement costs only the finite-coordinate budget plus that allocation. -/
theorem
    initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_eighthBudget
    (n r : ℕ) (B A W H : ℝ) (hn : n ≠ 0) (hr : r ≠ 0) {q : ℝ}
    (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H
          (factorialCauchyAllOrderCalibrationAmplitude r (q / 8)))ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) := by
  exact
    initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
      n r B A W H hn hr (by positivity)
      (eighthFailureBudget_le_twenty_mul_hiddenWidth hr hq_le_one) hB hA hW hH

end

end MMNNTrain
