import MMNNTrain.InitializationFactorialCauchyThresholdTail

/-!
The factorial Cauchy threshold's numerical tail remains summable after
restricting from all natural orders to the positive orders used by the hidden
derivative event.  This is a numerical series statement only.
-/

namespace MMNNTrain

noncomputable section

/-- The factorial Cauchy threshold is strictly positive at every positive
order. -/
theorem factorialCauchyThreshold_pos {m : ℕ} (_hm : 0 < m) :
    0 < factorialCauchyThreshold m := by
  unfold factorialCauchyThreshold
  positivity

/-- Restricting the full-order factorial Cauchy numerical tail to positive
orders preserves summability. -/
theorem summable_positiveOrder_factorialCauchyThresholdTailNNReal :
    Summable (fun m : {m : ℕ // 0 < m} =>
      factorialCauchyThresholdTailNNReal m) := by
  apply NNReal.summable_coe.mp
  change Summable ((fun m : ℕ =>
    (factorialCauchyThresholdTailNNReal m : ℝ)) ∘ Subtype.val)
  have hall : Summable (fun m : ℕ =>
      (factorialCauchyThresholdTailNNReal m : ℝ)) :=
    NNReal.summable_coe.mpr summable_factorialCauchyThresholdTailNNReal
  have hpositive := hall.subtype (fun m : ℕ => 0 < m)
  exact hpositive

end

end MMNNTrain
