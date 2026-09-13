import MMNNTrain.InitializationFullEntryFactorialProbabilityCalibration
import MMNNTrain.InitializationFactorialCauchyTailExponentialComparison

/-!
Probability calibration from explicit per-order lower bounds on the actual
factorial Cauchy exponents.  The summable comparison family is an input, not a
chosen threshold schedule.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Explicit lower bounds on every normalized factorial Cauchy exponent,
together with finiteness of their proposed exponential majorant, give a
lower bound for the complete full-entry hidden-analytic event. -/
theorem initialization_fullEntryFactorialCauchyHiddenGoodEvent_measure_lower_of_perOrder_exponent
    (n r : ℕ) (B A W H : ℝ)
    (s : Fin r × {m : ℕ // 0 < m} → ℝ) (hn : n ≠ 0)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hexponent : ∀ p : Fin r × {m : ℕ // 0 < m},
      s p ≤ (3 / 2 : ℝ) * ((p.2.1.factorial : ℝ) ^ 2 / (16 : ℝ) ^ p.2.1))
    (hmajorant :
      (∑' p : Fin r × {m : ℕ // 0 < m},
        ENNReal.ofReal (2 * Real.exp (-s p))) ≠ ∞) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      (∑' p : Fin r × {m : ℕ // 0 < m},
        ENNReal.ofReal (2 * Real.exp (-s p))).toReal) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) := by
  have hpoint : ∀ p : Fin r × {m : ℕ // 0 < m},
      factorialCauchyThresholdTail p.2 ≤ ENNReal.ofReal (2 * Real.exp (-s p)) := by
    intro p
    exact factorialCauchyThresholdTail_le_exp_neg_of_le_exponent p.2 (hexponent p)
  have htsum :
      (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2) ≤
        ∑' p : Fin r × {m : ℕ // 0 < m},
          ENNReal.ofReal (2 * Real.exp (-s p)) :=
    ENNReal.tsum_le_tsum hpoint
  have htailFinite :
      (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2) ≠ ∞ :=
    tsum_finiteRow_positiveOrder_factorialCauchyThresholdTail_ne_top r
  have htailReal :
      (∑' p : Fin r × {m : ℕ // 0 < m},
        factorialCauchyThresholdTail p.2).toReal ≤
        (∑' p : Fin r × {m : ℕ // 0 < m},
          ENNReal.ofReal (2 * Real.exp (-s p))).toReal :=
    (ENNReal.toReal_le_toReal htailFinite hmajorant).2 htsum
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m},
          ENNReal.ofReal (2 * Real.exp (-s p))).toReal) ≤
        1 - (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m},
            factorialCauchyThresholdTail p.2).toReal) := by
      apply sub_le_sub_left
      exact add_le_add_right htailReal _
    _ ≤ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) :=
      initialization_fullEntryFactorialCauchyHiddenGoodEvent_measure_lower_calibrated
        n r B A W H hn hB hA hW hH

end

end MMNNTrain
