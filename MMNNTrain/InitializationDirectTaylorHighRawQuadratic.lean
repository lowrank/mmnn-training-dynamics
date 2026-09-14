import MMNNTrain.TargetDirectTaylorCompressionGram
import MMNNTrain.TargetHighGramCoordinates

/-!
The high spectral direct-Taylor compression is a projection of the uncut
compression, so its covariance quadratic form is dominated by the raw one.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The high-sector direct-Taylor covariance is quadratically dominated by
the uncut direct-Taylor covariance, with no approximation error. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance_quadratic_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M tau f) f ≤
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M f)
        f := by
  let C := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M
  let P := sourceDirectTaylorHighSingularProjection e M tau
  let H := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M tau
  have hH : H = C.comp P := by
    dsimp only [H, C, P]
    rw [sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation,
      sourceInitialAmplitudeDirectTaylorHighApproximation,
      sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression,
      directTaylorCompressionAmbientCLM, ContinuousLinearMap.comp_assoc]
  have hP : ContinuousLinearMap.adjoint P = P := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact
      (Submodule.inner_starProjection_left_eq_right
        (sourceDirectTaylorHighSingularSubspace e M tau) x y).symm
  have hPnorm (x : InitialAmplitudeEuclideanSpace n) : ‖P x‖ ≤ ‖x‖ := by
    change ‖(sourceDirectTaylorHighSingularSubspace e M tau).starProjection x‖ ≤ ‖x‖
    exact (sourceDirectTaylorHighSingularSubspace e M tau).norm_starProjection_apply_le x
  change inner ℝ (H (ContinuousLinearMap.adjoint H f)) f ≤
    inner ℝ (C (ContinuousLinearMap.adjoint C f)) f
  calc
    inner ℝ (H (ContinuousLinearMap.adjoint H f)) f =
        inner ℝ (ContinuousLinearMap.adjoint H f) (ContinuousLinearMap.adjoint H f) :=
      (ContinuousLinearMap.adjoint_inner_right H (ContinuousLinearMap.adjoint H f) f).symm
    _ = ‖ContinuousLinearMap.adjoint H f‖ ^ 2 := real_inner_self_eq_norm_sq _
    _ = ‖P (ContinuousLinearMap.adjoint C f)‖ ^ 2 := by
      rw [hH, ContinuousLinearMap.adjoint_comp, hP]
      rfl
    _ ≤ ‖ContinuousLinearMap.adjoint C f‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hPnorm _)
    _ = inner ℝ (ContinuousLinearMap.adjoint C f) (ContinuousLinearMap.adjoint C f) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (C (ContinuousLinearMap.adjoint C f)) f :=
      ContinuousLinearMap.adjoint_inner_right C (ContinuousLinearMap.adjoint C f) f

namespace RealTrigPolynomial

/-- Restricting the high spectral sector to the two target coordinates can
only decrease the corresponding uncut direct-Taylor target Gram quadratic. -/
theorem directTaylorHighTargetGram_quadratic_le_directTaylorCompressionTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) (a : Fin 2 → ℝ) :
    dotProduct a (Matrix.mulVec (target.directTaylorHighTargetGram e M tau) a) ≤
      dotProduct a (Matrix.mulVec (target.directTaylorCompressionTargetGram e M) a) := by
  rw [target.directTaylorHighTargetGram_quadratic_eq_highCovariance,
    target.directTaylorCompressionTargetGram_quadratic_eq_covariance]
  exact sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance_quadratic_le
    e M tau (target.centeredTargetL2Synthesis (a 0) (a 1))

/-- A high-sector target-Gram lower form is also a lower form for the uncut
direct-Taylor target Gram. -/
theorem directTaylorCompressionTargetGram_quadratic_lower_of_directTaylorHighTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau kappa : ℝ)
    (hlower : ∀ a : Fin 2 → ℝ,
      kappa * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec (target.directTaylorHighTargetGram e M tau) a))
    (a : Fin 2 → ℝ) :
    kappa * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
      dotProduct a (Matrix.mulVec (target.directTaylorCompressionTargetGram e M) a) :=
  (hlower a).trans
    (target.directTaylorHighTargetGram_quadratic_le_directTaylorCompressionTargetGram e M tau a)

/-- A high-sector target-Gram lower form transfers to the initialized
covariance through the raw direct-Taylor route, without a threshold loss. -/
theorem normalizedOutputFeatureCovariance_lower_of_directTaylorHighTargetGram_via_raw
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta tau kappa : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      kappa * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M tau) a))
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (kappa - (2 * delta + delta ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply target.normalizedOutputFeatureCovariance_lower_of_directTaylorCompressionTargetGram
    hn z M hdelta
  intro a
  exact target.directTaylorCompressionTargetGram_quadratic_lower_of_directTaylorHighTargetGram
    (nonAmplitudeEnvironmentTuple n r z) M tau kappa hmatrix a
  exact hf

end RealTrigPolynomial

end

end MMNNTrain
