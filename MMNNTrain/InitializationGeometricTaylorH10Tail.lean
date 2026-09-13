import MMNNTrain.InitializationOuterH10TaylorEnvelope

/-!
An abstract geometric-Cauchy estimate for the scalar direct-Taylor tail.

This is deliberately an analytic interface rather than an assertion about a
random MMNN initialization.  A complex-analytic continuation argument may
provide the `HasRescaledCauchyTaylorCoefficientEnvelope` hypothesis; the
present file only converts that hypothesis into the concrete smooth-core
bounded-interval `H^10` Taylor estimate.  It does not identify the Taylor
polynomial with a Legendre projection.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A Cauchy-style derivative estimate with geometric Taylor-coefficient
scale `q`.  The factorial is present because this bounds derivatives, rather
than normalized Taylor coefficients. -/
def HasRescaledCauchyTaylorCoefficientEnvelope (f : ℝ → ℝ) (A q : ℝ) : Prop :=
  ∀ (ell : ℕ) (y : ℝ), y ∈ Icc (0 : ℝ) 1 →
    ‖iteratedDerivWithin ell (sourceTaylorRescaled f) (Icc 0 1) y‖ ≤
      A * ell.factorial * q ^ ell

/-- The derivative-wise direct-Taylor envelope obtained from the geometric
Cauchy envelope at order `M + 1`. -/
def geometricTaylorH10DerivativeEnvelope
    (M : ℕ) (A q : ℝ) (m : Fin 11) : ℝ :=
  sourceTaylorH10DerivativeEnvelope M
    (A * (M + 1).factorial * q ^ (M + 1)) m

/-- A geometric Cauchy derivative envelope gives an explicit smooth-core
`H^10` tail for the order-`M` direct Taylor candidate.  Thus any external
analytic argument which supplies `q < 1` has isolated all of the remaining
analytic content in its one coefficient-envelope hypothesis. -/
theorem normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_geometric_envelope
    {f : ℝ → ℝ} (M : ℕ) (hM : 10 ≤ M) {A q : ℝ}
    (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hg : ContDiff ℝ (M + 1) (sourceTaylorRescaled f))
    (henvelope : HasRescaledCauchyTaylorCoefficientEnvelope f A q) :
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
  · intro y hy
    exact henvelope (M + 1) y hy

/-- The geometric tail parameter factors exactly out of every derivative
envelope.  This records the exponential factor separately from the explicit
finite-order polynomial/factorial loss. -/
theorem geometricTaylorH10DerivativeEnvelope_factor
    (M : ℕ) (A q : ℝ) (m : Fin 11) :
    geometricTaylorH10DerivativeEnvelope M A q m =
      q ^ (M + 1) *
        ((1 / 2 : ℝ) ^ m.1 * A * (M + 1).factorial / (M - m.1).factorial) := by
  unfold geometricTaylorH10DerivativeEnvelope sourceTaylorH10DerivativeEnvelope
  ring

end

end MMNNTrain
