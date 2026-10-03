import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterWeightRowLinearTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowVarianceEnvelope

/-!
Deterministic variance-proxy envelopes for a complex linear functional of an
initialized outer-weight row.  The coefficient vector remains fixed here;
there is no tail integration, hidden-field identification, or adaptive claim.
-/

namespace MMNNTrain

noncomputable section

/-- Uniform complex coefficient control bounds the exact real-part
outer-row Gaussian variance proxy by `H² / 3`. -/
theorem complexOuterWeightRowRealVarianceProxy_le_sq_div_three
    (r : ℕ) (a : Fin r → ℂ) (hr : r ≠ 0) {H : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ H) :
    (complexOuterWeightRowRealVarianceProxy r a : ℝ) ≤ H ^ 2 / 3 := by
  unfold complexOuterWeightRowRealVarianceProxy
  apply outerWeightLinearVarianceProxy_le_sq_div_three r (fun i => (a i).re) hr
  intro i
  exact (Complex.abs_re_le_norm (a i)).trans (ha i)

/-- Uniform complex coefficient control bounds the exact imaginary-part
outer-row Gaussian variance proxy by the same scalar `H² / 3`. -/
theorem complexOuterWeightRowImagVarianceProxy_le_sq_div_three
    (r : ℕ) (a : Fin r → ℂ) (hr : r ≠ 0) {H : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ H) :
    (complexOuterWeightRowImagVarianceProxy r a : ℝ) ≤ H ^ 2 / 3 := by
  unfold complexOuterWeightRowImagVarianceProxy
  apply outerWeightLinearVarianceProxy_le_sq_div_three r (fun i => (a i).im) hr
  intro i
  exact (Complex.abs_im_le_norm (a i)).trans (ha i)

end

end MMNNTrain
