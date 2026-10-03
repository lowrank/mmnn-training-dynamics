import MMNNTrain.Initialization.Covariance.InitializationOutputCovarianceNorm
import MMNNTrain.Model.Target.TargetCenteredCoordinateCoercivity
import MMNNTrain.Model.Target.TargetHighGramDeterminantLowerBound

/-!
An explicit upper trace certificate for the two-coordinate direct-Taylor high
Gram.  It is derived solely from the initialized output contraction and the
direct-Taylor covariance approximation, so it introduces no new analytic
population hypothesis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The direct-Taylor high covariance has the explicit norm cap inherited
from the unit-bounded initialized output covariance. -/
theorem opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance_le_of_error
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) {δ τ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ δ) (hτ : 0 < τ) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ‖ ≤
      (1 + (δ + τ)) ^ 2 := by
  have happrox :
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e -
          sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ‖ ≤
        2 * (δ + τ) + (δ + τ) ^ 2 := by
    exact
      opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_sub_directTaylorHighCovariance_le_of_error
        hn e M hδ hτ
  have hraw : ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ ≤ 1 :=
    opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_le_one hn e
  calc
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ‖ =
        ‖(sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ -
            sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e) +
          sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ := by
      congr 1
      module
    _ ≤ ‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ -
          sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ +
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ :=
      norm_add_le _ _
    _ = ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e -
          sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ‖ +
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ := by
      rw [norm_sub_rev]
    _ ≤ (2 * (δ + τ) + (δ + τ) ^ 2) + 1 := add_le_add happrox hraw
    _ = (1 + (δ + τ)) ^ 2 := by ring

private theorem directTaylorHighTargetGram_diagonal_eq_highCovariance
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (τ : ℝ) (i : Fin 2) :
    target.directTaylorHighTargetGram e M τ i i =
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ
          (target.centeredTargetL2Basis i))
        (target.centeredTargetL2Basis i) := by
  change inner ℝ
      (ContinuousLinearMap.adjoint
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ)
        (target.centeredTargetL2Basis i))
      (ContinuousLinearMap.adjoint
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ)
        (target.centeredTargetL2Basis i)) =
    inner ℝ
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ
        (ContinuousLinearMap.adjoint
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ)
          (target.centeredTargetL2Basis i)))
      (target.centeredTargetL2Basis i)
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

/-- The trace of the two-coordinate direct-Taylor high Gram has an explicit
upper bound supplied by the raw covariance cap and direct-Taylor error. -/
theorem directTaylorHighTargetGram_trace_le_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {δ τ : ℝ} (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ δ)
    (hτ : 0 < τ) :
    target.directTaylorHighTargetGram e M τ 0 0 + target.directTaylorHighTargetGram e M τ 1 1 ≤
      (1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) := by
  let C := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ
  let B : ℝ := (1 + (δ + τ)) ^ 2
  have hC : ‖C‖ ≤ B := by
    dsimp only [C, B]
    exact
      opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance_le_of_error
        hn e M hδ hτ
  have hone : ‖oneL2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_oneL2_self_eq_one]
  have hcentered : ‖target.centeredTargetL2‖ ^ 2 = target.centeredTargetL2Energy := by
    simpa only [centeredTargetL2Energy] using
      (real_inner_self_eq_norm_sq target.centeredTargetL2).symm
  have h00 : target.directTaylorHighTargetGram e M τ 0 0 ≤ B := by
    rw [target.directTaylorHighTargetGram_diagonal_eq_highCovariance e M τ 0]
    change inner ℝ (C oneL2) oneL2 ≤ B
    calc
      inner ℝ (C oneL2) oneL2 ≤ ‖C oneL2‖ * ‖oneL2‖ := real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖oneL2‖) * ‖oneL2‖ := by
        gcongr
        exact C.le_opNorm oneL2
      _ = ‖C‖ * ‖oneL2‖ ^ 2 := by ring
      _ ≤ B * ‖oneL2‖ ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = B := by rw [hone, mul_one]
  have h11 : target.directTaylorHighTargetGram e M τ 1 1 ≤ B * target.centeredTargetL2Energy := by
    rw [target.directTaylorHighTargetGram_diagonal_eq_highCovariance e M τ 1]
    change inner ℝ (C target.centeredTargetL2) target.centeredTargetL2 ≤
      B * target.centeredTargetL2Energy
    calc
      inner ℝ (C target.centeredTargetL2) target.centeredTargetL2 ≤
          ‖C target.centeredTargetL2‖ * ‖target.centeredTargetL2‖ := real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖target.centeredTargetL2‖) * ‖target.centeredTargetL2‖ := by
        gcongr
        exact C.le_opNorm target.centeredTargetL2
      _ = ‖C‖ * ‖target.centeredTargetL2‖ ^ 2 := by ring
      _ ≤ B * ‖target.centeredTargetL2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = B * target.centeredTargetL2Energy := by rw [hcentered]
  calc
    target.directTaylorHighTargetGram e M τ 0 0 + target.directTaylorHighTargetGram e M τ 1 1 ≤
        B + B * target.centeredTargetL2Energy := add_le_add h00 h11
    _ = B * (1 + target.centeredTargetL2Energy) := by ring

/-- The explicit trace certificate removes the trace premise from the
two-by-two direct-Taylor high-Gram determinant reduction. -/
theorem directTaylorHighTargetGram_quadratic_lower_of_det_lower_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {δ τ d : ℝ} (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ δ)
    (hτ : 0 < τ) (hd : 0 ≤ d) (hdet : d ≤ (target.directTaylorHighTargetGram e M τ).det)
    (a : Fin 2 → ℝ) :
    (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy)) *
        (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
      dotProduct a (Matrix.mulVec (target.directTaylorHighTargetGram e M τ) a) := by
  apply target.directTaylorHighTargetGram_quadratic_lower_of_det_lower_trace_upper e M τ hd hdet
  · exact target.directTaylorHighTargetGram_trace_le_of_error hn e M hδ hτ
  · have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hδ
    have hsum_pos : 0 < 1 + (δ + τ) := by linarith
    have henergy_nonneg : 0 ≤ target.centeredTargetL2Energy :=
      target.centeredTargetL2Energy_nonneg
    positivity

/-- The same explicit trace certificate removes the trace premise in the
high-covariance target-subspace lower bound. -/
theorem directTaylorHighCovariance_quadratic_lower_on_target_of_det_lower_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {δ τ d : ℝ} (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ δ)
    (hτ : 0 < τ) (hd : 0 ≤ d) (hdet : d ≤ (target.directTaylorHighTargetGram e M τ).det)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy)) * ‖f‖ ^ 2 ≤
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ f) f := by
  exact target.directTaylorHighCovariance_quadratic_lower_on_target_of_matrix e M τ
    (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
      max 1 target.centeredTargetL2Energy))
    (fun a ↦ target.directTaylorHighTargetGram_quadratic_lower_of_det_lower_of_error
      hn e M hδ hτ hd hdet a)
    f hf

end RealTrigPolynomial

end

end MMNNTrain
