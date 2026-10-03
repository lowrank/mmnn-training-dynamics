import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorDerivativeAllOrderTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyPositiveTail

/-!
The factorial Cauchy threshold can be inserted into the actual all-positive-
order hidden derivative event.  Its explicit probability series is finite
over both the finite row index and the positive derivative orders.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The factorial Cauchy numerical tail remains finite after adding the finite
hidden-row index. -/
theorem tsum_finiteRow_positiveOrder_factorialCauchyThresholdTail_ne_top
    (r : ℕ) :
    (∑' p : Fin r × {m : ℕ // 0 < m},
      factorialCauchyThresholdTail p.2) ≠ ∞ := by
  let f : Fin r → {m : ℕ // 0 < m} → ℝ≥0∞ :=
    fun _ m => factorialCauchyThresholdTail m
  change (∑' p : Fin r × {m : ℕ // 0 < m}, f p.1 p.2) ≠ ∞
  rw [ENNReal.tsum_prod, tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro i _
  simpa only [f] using
    tsum_positiveOrder_factorialCauchyThresholdTail_ne_top

/-- The actual all-positive-order hidden derivative event has the explicit
factorial Cauchy Gaussian tail series. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrder_factorialCauchyThreshold_absTail_measure_le
    (n r : ℕ) (hn : n ≠ 0) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r factorialCauchyThreshold) ≤
      ∑' p : Fin r × {m : ℕ // 0 < m},
        factorialCauchyThresholdTail p.2 := by
  simpa only [factorialCauchyThresholdTail] using
    (initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamily_absTail_measure_le_four_pow_div_three
      n r factorialCauchyThreshold hn
      (fun m hm => factorialCauchyThreshold_pos hm))

end

end MMNNTrain
