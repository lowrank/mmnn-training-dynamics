import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyAllOrderEvent

/-!
The factorial all-positive-order hidden derivative tail bound in real-measure
form.  This is the probability input for intersecting it with full entry.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The actual factorial all-positive-order hidden derivative tail has its
explicit finite Gaussian series as a real-measure upper bound. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrder_factorialCauchyThreshold_real_measure_le
    (n r : ℕ) (hn : n ≠ 0) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r factorialCauchyThreshold) ≤
      (∑' p : Fin r × {m : ℕ // 0 < m},
        factorialCauchyThresholdTail p.2).toReal := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  have htail :=
    initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrder_factorialCauchyThreshold_absTail_measure_le
      n r hn
  rw [Measure.real]
  exact (ENNReal.toReal_le_toReal
    (MeasureTheory.measure_ne_top _ _)
    (tsum_finiteRow_positiveOrder_factorialCauchyThresholdTail_ne_top r)).2 htail

end

end MMNNTrain
