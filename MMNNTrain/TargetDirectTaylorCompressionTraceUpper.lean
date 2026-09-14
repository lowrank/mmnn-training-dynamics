import MMNNTrain.InitializationOutputCovarianceNorm
import MMNNTrain.TargetDirectTaylorCompressionGram

/-!
An explicit trace upper bound for the uncut direct-Taylor target Gram.  The
bound is deterministic and removes trace control from the remaining raw-Gram
analytic lower-tail problem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The raw direct-Taylor compression covariance inherits a norm cap from the
unit initialized output covariance and the direct-Taylor approximation error. -/
theorem opNorm_sourceOutputDirectTaylorCompressionCovariance_le_of_error
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) {delta : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ delta) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M‖ ≤
      (1 + delta) ^ 2 := by
  have happrox :
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e -
          sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M‖ ≤
        2 * delta + delta ^ 2 :=
    opNorm_sourceOutputCovariance_sub_directTaylorCompressionCovariance_le_of_error
      hn e M hdelta
  have hactual : ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ ≤ 1 :=
    opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_le_one hn e
  calc
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M‖ =
        ‖(sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M -
            sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e) +
          sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ := by
      congr 1
      module
    _ ≤ ‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M -
          sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ +
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ :=
      norm_add_le _ _
    _ = ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e -
          sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M‖ +
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e‖ := by
      rw [norm_sub_rev]
    _ ≤ (2 * delta + delta ^ 2) + 1 := add_le_add happrox hactual
    _ = (1 + delta) ^ 2 := by ring

namespace RealTrigPolynomial

private theorem directTaylorCompressionTargetGram_diagonal_eq_compressionCovariance
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (i : Fin 2) :
    target.directTaylorCompressionTargetGram e M i i =
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M
          (target.centeredTargetL2Basis i))
        (target.centeredTargetL2Basis i) := by
  change inner ℝ
      (ContinuousLinearMap.adjoint
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M)
        (target.centeredTargetL2Basis i))
      (ContinuousLinearMap.adjoint
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M)
        (target.centeredTargetL2Basis i)) =
    inner ℝ
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M
        (ContinuousLinearMap.adjoint
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M)
          (target.centeredTargetL2Basis i)))
      (target.centeredTargetL2Basis i)
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

/-- The trace of the finite raw target Gram has an explicit deterministic
upper bound; hence trace control is not an additional analytic certificate. -/
theorem directTaylorCompressionTargetGram_trace_le_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {delta : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ delta) :
    target.directTaylorCompressionTargetGram e M 0 0 +
        target.directTaylorCompressionTargetGram e M 1 1 ≤
      (1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) := by
  let C := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M
  let B : ℝ := (1 + delta) ^ 2
  have hC : ‖C‖ ≤ B := by
    dsimp only [C, B]
    exact opNorm_sourceOutputDirectTaylorCompressionCovariance_le_of_error hn e M hdelta
  have hone : ‖oneL2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_oneL2_self_eq_one]
  have hcentered : ‖target.centeredTargetL2‖ ^ 2 = target.centeredTargetL2Energy := by
    simpa only [centeredTargetL2Energy] using
      (real_inner_self_eq_norm_sq target.centeredTargetL2).symm
  have h00 : target.directTaylorCompressionTargetGram e M 0 0 ≤ B := by
    rw [target.directTaylorCompressionTargetGram_diagonal_eq_compressionCovariance e M 0]
    change inner ℝ (C oneL2) oneL2 ≤ B
    calc
      inner ℝ (C oneL2) oneL2 ≤ ‖C oneL2‖ * ‖oneL2‖ := real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖oneL2‖) * ‖oneL2‖ := by
        gcongr
        exact C.le_opNorm oneL2
      _ = ‖C‖ * ‖oneL2‖ ^ 2 := by ring
      _ ≤ B * ‖oneL2‖ ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = B := by rw [hone, mul_one]
  have h11 : target.directTaylorCompressionTargetGram e M 1 1 ≤
      B * target.centeredTargetL2Energy := by
    rw [target.directTaylorCompressionTargetGram_diagonal_eq_compressionCovariance e M 1]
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
    target.directTaylorCompressionTargetGram e M 0 0 +
        target.directTaylorCompressionTargetGram e M 1 1 ≤
        B + B * target.centeredTargetL2Energy := add_le_add h00 h11
    _ = B * (1 + target.centeredTargetL2Energy) := by ring

/-- The raw determinant alone gives the weighted target-Gram lower form, since
the preceding deterministic trace estimate supplies the second hypothesis. -/
theorem directTaylorCompressionTargetGram_quadratic_lower_of_det_lower_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {delta d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ delta)
    (hd : 0 ≤ d) (hdet : d ≤ (target.directTaylorCompressionTargetGram e M).det)
    (a : Fin 2 → ℝ) :
    (d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy)) *
        (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
      dotProduct a (Matrix.mulVec (target.directTaylorCompressionTargetGram e M) a) := by
  apply target.directTaylorCompressionTargetGram_quadratic_lower_of_det_lower_trace_upper
    e M hd hdet
  · exact target.directTaylorCompressionTargetGram_trace_le_of_error hn e M hdelta
  · have hdelta_nonneg : 0 ≤ delta := (norm_nonneg _).trans hdelta
    have hsum_pos : 0 < 1 + delta := by linarith
    have henergy_nonneg : 0 ≤ target.centeredTargetL2Energy :=
      target.centeredTargetL2Energy_nonneg
    positivity

/-- The raw determinant alone gives the actual initialized target covariance
lower form with no spectral cutoff and no independent trace hypothesis. -/
theorem normalizedOutputFeatureCovariance_lower_of_directTaylorCompression_det_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
      max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply target.normalizedOutputFeatureCovariance_lower_of_directTaylorCompressionTargetGram
    hn z M hdelta
  intro a
  exact target.directTaylorCompressionTargetGram_quadratic_lower_of_det_lower_of_error
    hn (nonAmplitudeEnvironmentTuple n r z) M hdelta hd hdet a
  exact hf

end RealTrigPolynomial

end

end MMNNTrain
