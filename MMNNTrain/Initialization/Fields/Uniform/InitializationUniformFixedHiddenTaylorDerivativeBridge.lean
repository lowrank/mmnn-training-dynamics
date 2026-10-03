import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorConditionalTail

/-!
The deterministic identification between the uniform-fixed-block Taylor
functional and the actual initialized hidden-coordinate derivative.

Only positive orders are involved: at order zero the hidden bias contributes
and the row-linear functional is not the whole coefficient.
-/

namespace MMNNTrain

noncomputable section

/-- At every positive order, the row-linear functional formed from the
randomized uniform fixed block is exactly the source-rescaled hidden Taylor
derivative of the decoded initialization. -/
theorem uniformFixedBlockHiddenTaylorLinearFunctional_eq_iteratedDerivWithin
    {n r : ℕ} (i : Fin r) (z : InitializationCoordinate n r → ℝ)
    (m : ℕ) (hm : 0 < m) :
    uniformFixedBlockHiddenTaylorLinearFunctional n r
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z) m =
      iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Set.Icc 0 1) 0 := by
  rw [iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_linearPart
    (decodeInitialization z).1 (decodeInitialization z).2 i m hm]
  unfold uniformFixedBlockHiddenTaylorLinearFunctional
    initializationHiddenWeightRowVector sourceRescaledHiddenTaylorLinearPart
  apply Finset.sum_congr rfl
  intro j _
  rw [decodeInitialization_hiddenWeight]
  rfl

end

end MMNNTrain
