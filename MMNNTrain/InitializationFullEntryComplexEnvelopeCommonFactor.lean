import MMNNTrain.InitializationFullEntryComplexTaylorH10ResidualBound

/-!
Reusable scalar extraction of a nonnegative common factor from an
output/response square-root aggregate.  This is only algebraic aggregation;
it does not simplify source normalization or the outer-weight scale.
-/

namespace MMNNTrain

noncomputable section

/-- A nonnegative common scalar factor passes exactly through the square root
of a two-component weighted square aggregate. -/
theorem sqrt_weighted_output_response_sq_common_factor
    (a b q U V : ℝ) (hq : 0 ≤ q) :
    √(a * (q * U) ^ 2 + b * (q * V) ^ 2) =
      q * √(a * U ^ 2 + b * V ^ 2) := by
  rw [show a * (q * U) ^ 2 + b * (q * V) ^ 2 =
    q ^ 2 * (a * U ^ 2 + b * V ^ 2) by ring]
  rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq_eq_abs, abs_of_nonneg hq]

end

end MMNNTrain
