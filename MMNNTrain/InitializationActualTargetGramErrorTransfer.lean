import MMNNTrain.InitializationActualTargetGramCovariance
import MMNNTrain.TargetDirectTaylorCompressionGram

/-!
Entrywise transfer from the Cauchy-controlled source-map error to the exact
raw two-target Gram.  This uses the literal actual covariance bridge and has
no factorial coordinate-envelope loss.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A raw direct-Taylor target-Gram entry is the corresponding bilinear form
of its direct-Taylor compression covariance. -/
theorem directTaylorCompressionTargetGram_apply_eq_compressionCovariance
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (i j : Fin 2) :
    target.directTaylorCompressionTargetGram e M i j =
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance
          e M (target.centeredTargetL2Basis i))
        (target.centeredTargetL2Basis j) := by
  change inner ℝ
      (ContinuousLinearMap.adjoint
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M)
        (target.centeredTargetL2Basis i))
      (ContinuousLinearMap.adjoint
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M)
        (target.centeredTargetL2Basis j)) =
    inner ℝ
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M
        (ContinuousLinearMap.adjoint
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M)
          (target.centeredTargetL2Basis i)))
      (target.centeredTargetL2Basis j)
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

/-- A source direct-Taylor error controls every raw direct-Taylor target-Gram
entry relative to the literal actual target Gram. -/
theorem abs_directTaylorCompressionTargetGram_sub_actualTargetGram_le_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta) (i j : Fin 2) :
    |target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j -
        target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j| ≤
      (2 * delta + delta ^ 2) * ‖target.centeredTargetL2Basis i‖ *
        ‖target.centeredTargetL2Basis j‖ := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let direct :=
    sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M
  let actual := sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e
  have hcov : ‖actual - direct‖ ≤ 2 * delta + delta ^ 2 := by
    dsimp only [actual, direct]
    exact
      opNorm_sourceOutputCovariance_sub_directTaylorCompressionCovariance_le_of_error
        hn e M hdelta
  have herror : ‖direct - actual‖ ≤ 2 * delta + delta ^ 2 := by
    rw [norm_sub_rev]
    exact hcov
  rw [target.directTaylorCompressionTargetGram_apply_eq_compressionCovariance e M i j,
    target.actualTargetGram_apply_eq_sourceOutputCovariance z i j]
  change |inner ℝ (direct (target.centeredTargetL2Basis i))
      (target.centeredTargetL2Basis j) -
      inner ℝ (actual (target.centeredTargetL2Basis i))
        (target.centeredTargetL2Basis j)| ≤ _
  calc
    |inner ℝ (direct (target.centeredTargetL2Basis i)) (target.centeredTargetL2Basis j) -
        inner ℝ (actual (target.centeredTargetL2Basis i))
          (target.centeredTargetL2Basis j)| =
        |inner ℝ ((direct - actual) (target.centeredTargetL2Basis i))
          (target.centeredTargetL2Basis j)| := by
          congr 1
          rw [sub_apply, inner_sub_left]
    _ ≤ ‖(direct - actual) (target.centeredTargetL2Basis i)‖ *
          ‖target.centeredTargetL2Basis j‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖direct - actual‖ * ‖target.centeredTargetL2Basis i‖) *
          ‖target.centeredTargetL2Basis j‖ := by
          gcongr
          exact (direct - actual).le_opNorm _
    _ ≤ (2 * delta + delta ^ 2) * ‖target.centeredTargetL2Basis i‖ *
          ‖target.centeredTargetL2Basis j‖ := by
          gcongr

end RealTrigPolynomial

end

end MMNNTrain
