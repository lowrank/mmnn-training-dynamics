import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorDerivativeThresholdFamilyTail

/-!
The finite selected-order hidden-derivative tail bound extends directly to a
countable union over all positive orders.  The conclusion is deliberately an
explicit `tsum` bound; summability of a particular threshold schedule is a
separate analytic choice.

No complex-circle, analytic-envelope, or outer-layer conclusion is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The event that some positive-order decoded source-rescaled hidden
derivative exceeds its order-dependent threshold. -/
def initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
    (n r : ℕ) (τ : ℕ → ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ p : Fin r × {m : ℕ // 0 < m},
    {z | τ p.2 ≤ |iteratedDerivWithin p.2
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 p.1)) (Icc 0 1) 0|}

/-- Under the initialization law, the countable all-positive-order hidden
derivative tail event is bounded by the explicit Gaussian tail `tsum`.
The theorem leaves convergence of that `tsum` to the chosen threshold family. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamily_absTail_measure_le_four_pow_div_three
    (n r : ℕ) (τ : ℕ → ℝ) (hn : n ≠ 0) (hτ : ∀ m, 0 < m → 0 < τ m) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r τ) ≤
      ∑' p : Fin r × {m : ℕ // 0 < m},
        ENNReal.ofReal
          (2 * Real.exp (-τ p.2 ^ 2 / (2 * ((4 : ℝ) ^ (p.2 : ℕ) / 3)))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
          n r τ) ≤
      ∑' p : Fin r × {m : ℕ // 0 < m},
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          {z | τ p.2 ≤ |iteratedDerivWithin p.2
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 p.1)) (Icc 0 1) 0|} :=
      measure_iUnion_le _
    _ ≤ ∑' p : Fin r × {m : ℕ // 0 < m},
        ENNReal.ofReal
          (2 * Real.exp (-τ p.2 ^ 2 / (2 * ((4 : ℝ) ^ (p.2 : ℕ) / 3)))) := by
      refine ENNReal.tsum_le_tsum fun p => ?_
      have heq :
          {z | τ p.2 ≤ |iteratedDerivWithin p.2
            (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
              (decodeInitialization z).2 p.1)) (Icc 0 1) 0|} =
          {z | τ p.2 ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
            (initializationUniformFixedBlock n r z)
            (initializationHiddenWeightRowVector n r p.1 z) p.2|} := by
        ext z
        simp only [Set.mem_ofPred_eq]
        rw [uniformFixedBlockHiddenTaylorLinearFunctional_eq_iteratedDerivWithin
          p.1 z p.2 p.2.2]
      rw [heq]
      exact
        initialization_uniformFixedBlockHiddenTaylorLinearFunctional_absTail_measure_le_four_pow_div_three
          n r p.1 p.2 hn p.2.2 (hτ p.2 p.2.2)

end

end MMNNTrain
