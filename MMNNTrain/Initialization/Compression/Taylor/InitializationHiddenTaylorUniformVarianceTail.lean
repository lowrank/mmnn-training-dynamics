import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorVarianceEnvelope
import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorZeroVarianceTail

/-!
The fixed-order hidden Taylor tail with the deterministic unit-frequency
variance envelope substituted into its exponent.  This remains a statement
for one row, one order, and one deterministic fixed block.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- On the deterministic unit-frequency support, a positive-order
source-rescaled hidden Taylor derivative has the explicit row-wise Gaussian
tail with variance upper bound `4^m / 3`.  The zero exact-variance branch is
handled pointwise, so this does not hide a division by zero. -/
theorem initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_le_four_pow_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (m : ℕ) (hm : 0 < m)
    (hn : n ≠ 0) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) := by
  by_cases hzero : sourceRescaledHiddenTaylorVarianceProxy fixed m = 0
  · rw [initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_eq_zero_of_varianceProxy_eq_zero
      fixed i m hm hn hzero hε]
    positivity
  · have hvariancePos : 0 < (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ) := by
      rw [NNReal.coe_pos]
      exact (pos_iff_ne_zero).mpr hzero
    have hvarianceLe : (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ) ≤
        (4 : ℝ) ^ m / 3 :=
      sourceRescaledHiddenTaylorVarianceProxy_le_four_pow_div_three fixed m hn hfrequency
    have hdenomLe : 2 * (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ) ≤
        2 * ((4 : ℝ) ^ m / 3) :=
      mul_le_mul_of_nonneg_left hvarianceLe (by norm_num)
    have hdiv : ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)) ≤
        ε ^ 2 / (2 * (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg ε)
      · positivity
      · exact hdenomLe
    have hexponent : -ε ^ 2 / (2 * (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ)) ≤
        -ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3)) := by
      rw [neg_div, neg_div]
      exact neg_le_neg hdiv
    calc
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ |iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) 0|} ≤
          2 * Real.exp (-ε ^ 2 /
            (2 * (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ))) :=
        initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_le fixed i m hm hε.le
      _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by norm_num)

end

end MMNNTrain
