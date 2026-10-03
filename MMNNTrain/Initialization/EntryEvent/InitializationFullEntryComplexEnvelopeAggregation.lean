import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexEnvelopeAmplitudeRelation

/-!
Scalar aggregation algebra for one output envelope and `r` response
envelopes.  This contains no covariance, Taylor-degree, or dynamics claim.
-/

namespace MMNNTrain

noncomputable section

/-- Exact extraction of the width factor from a finite output/response
square-root aggregate.  No sign conditions on the scalar envelopes are
needed for this identity. -/
theorem sqrt_nat_weighted_output_response_sq_sum_eq
    (n r : ℕ) (U V : ℝ) :
    √((n : ℝ) * U ^ 2 + (r : ℝ) * (n : ℝ) * V ^ 2) =
      √(n : ℝ) * √(U ^ 2 + (r : ℝ) * V ^ 2) := by
  rw [show (n : ℝ) * U ^ 2 + (r : ℝ) * (n : ℝ) * V ^ 2 =
    (n : ℝ) * (U ^ 2 + (r : ℝ) * V ^ 2) by ring]
  exact Real.sqrt_mul (Nat.cast_nonneg n) _

end

end MMNNTrain
