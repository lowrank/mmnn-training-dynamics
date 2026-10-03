import MMNNTrain.Initialization.Compression.Taylor.InitializationGeometricTaylorH10Tail

/-!
The finite-order geometric direct-Taylor tail interface.

The `H^10` Taylor estimate consumes the Cauchy bound only at derivative order
`M + 1`.  This file exposes that smaller interface, so applications need not
package bounds for every derivative order merely to control one order-`M`
Taylor remainder.  It makes no random-MMNN or analytic-continuation claim.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A pointwise order-`M+1` geometric derivative estimate gives the same
explicit direct-Taylor `H^10` tail as the all-orders Cauchy interface. -/
theorem normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_finite_geometric_envelope
    {f : ℝ → ℝ} (M : ℕ) (hM : 10 ≤ M) {A q : ℝ}
    (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hg : ContDiff ℝ (M + 1) (sourceTaylorRescaled f))
    (henvelope : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (M + 1) (sourceTaylorRescaled f) (Icc 0 1) y‖ ≤
        A * (M + 1).factorial * q ^ (M + 1)) :
    normalizedIntervalH10Norm
      (f - sourcePolynomialTest (sourceTaylorPolynomial f M))
      ((contDiff_of_contDiff_sourceTaylorRescaled f 10
        (hg.of_le (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest (sourceTaylorPolynomial f M) 10)) ≤
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A q m ^ 2) := by
  apply normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_rescaled_envelope
    M hM
  · exact mul_nonneg (mul_nonneg hA (by positivity)) (pow_nonneg hq _)
  · exact hg
  · exact henvelope

end

end MMNNTrain
