import MMNNTrain.InitializationFullEntryFactorialProbabilityCalibration

/-!
Conditional conversion of a factorial-series tail estimate into a clean
full-entry hidden-analytic probability bound.  The tail comparison remains an
explicit hypothesis: this file neither chooses thresholds nor assumes
independence.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The real exponential is exactly its factorial power series. -/
theorem tsum_pow_div_real_factorial_eq_exp (x : ℝ) :
    (∑' m : ℕ, x ^ m / (m.factorial : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  apply tsum_congr
  intro m
  simp only [smul_eq_mul, inv_eq_one_div]
  ring

/-- A supplied factorial-series estimate for the all-order hidden tail gives
an exponential-form lower bound for the complete initialization good event. -/
theorem initialization_fullEntryFactorialCauchyHiddenGoodEvent_measure_lower_of_factorial_series
    (n r : ℕ) (B A W H c x : ℝ) (hn : n ≠ 0)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (htail :
      (∑' p : Fin r × {m : ℕ // 0 < m},
        factorialCauchyThresholdTail p.2).toReal ≤
        c * ∑' m : ℕ, x ^ m / (m.factorial : ℝ)) :
    1 - (fullEntryGaussianFailureBudget n r B A W H + c * Real.exp x) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) := by
  have htailExp :
      (∑' p : Fin r × {m : ℕ // 0 < m},
        factorialCauchyThresholdTail p.2).toReal ≤ c * Real.exp x := by
    rw [← tsum_pow_div_real_factorial_eq_exp x]
    exact htail
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H + c * Real.exp x) ≤
        1 - (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m},
            factorialCauchyThresholdTail p.2).toReal) := by
      apply sub_le_sub_left
      exact add_le_add_right htailExp _
    _ ≤ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) :=
      initialization_fullEntryFactorialCauchyHiddenGoodEvent_measure_lower_calibrated
        n r B A W H hn hB hA hW hH

end

end MMNNTrain
