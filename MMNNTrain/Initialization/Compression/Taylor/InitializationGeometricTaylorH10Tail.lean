import MMNNTrain.Initialization.ProbabilityBounds.InitializationOuterH10TaylorEnvelope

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

/-- Exact extraction of the radius-two Cauchy factor from a standardized
finite `H^10` derivative envelope.  This is deterministic finite-sum
algebra, so it can be shared by every radius-two Cauchy field without making
an analytic-continuation or rate assertion. -/
theorem scaled_geometricTaylorH10Envelope_radiusTwo_factor
    (n M : ℕ) (A : ℝ) :
    |(Real.sqrt (n : ℝ))⁻¹| *
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A (2 : ℝ)⁻¹ m ^ 2) =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (|(Real.sqrt (n : ℝ))⁻¹| *
          √(∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
              (M - m.1).factorial) ^ 2)) := by
  have hq : 0 ≤ ((2 : ℝ)⁻¹) ^ (M + 1) := by positivity
  have hsum :
      (∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A (2 : ℝ)⁻¹ m ^ 2) =
        (((2 : ℝ)⁻¹) ^ (M + 1)) ^ 2 *
          ∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
              (M - m.1).factorial) ^ 2 := by
    calc
      (∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A (2 : ℝ)⁻¹ m ^ 2) =
          ∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ (M + 1) *
              (((1 / 2 : ℝ)) ^ m.1 * A * (M + 1).factorial /
                (M - m.1).factorial)) ^ 2 := by
          simp_rw [geometricTaylorH10DerivativeEnvelope_factor]
      _ = ∑ m : Fin 11, (((2 : ℝ)⁻¹) ^ (M + 1)) ^ 2 *
          (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
            (M - m.1).factorial) ^ 2 := by
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ = (((2 : ℝ)⁻¹) ^ (M + 1)) ^ 2 *
          ∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
              (M - m.1).factorial) ^ 2 := by
          rw [Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg (((2 : ℝ)⁻¹) ^ (M + 1))),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hq]
  ring_nf

/-- A nonnegative scalar factors exactly from a finite square-root sum of
squares. -/
theorem sqrt_sum_sq_mul_factor
    {ι : Type*} [Fintype ι] (q : ℝ) (hq : 0 ≤ q) (f : ι → ℝ) :
    √(∑ i, (q * f i) ^ 2) = q * √(∑ i, (f i) ^ 2) := by
  have hsum : (∑ i, (q * f i) ^ 2) = q ^ 2 * ∑ i, (f i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq_eq_abs, abs_of_nonneg hq]

end

end MMNNTrain
