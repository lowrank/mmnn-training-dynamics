import MMNNTrain.InitializationActualTargetGramDeterminantTransfer
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceDeterminantTail
import MMNNTrain.TargetDirectTaylorCompressionTraceUpper

/-!
The pathwise bridge from a raw direct-Taylor determinant certificate to the
actual bounded target-test determinant.  The source-covariance error controls
both the entrywise Gram difference and the absolute raw entries, so the
finite two-by-two determinant estimate can be run in the reverse direction.
This is deterministic; no probability estimate is hidden here.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- A norm cap for one raw direct-Taylor target-Gram entry. -/
def directTaylorCompressionTargetGramEntryCap
    (target : RealTrigPolynomial) (delta : ℝ) (i j : Fin 2) : ℝ :=
  (1 + delta) ^ 2 * ‖target.centeredTargetL2Basis i‖ *
    ‖target.centeredTargetL2Basis j‖

/-- The determinant loss for replacing the raw direct-Taylor Gram by the
actual initialized target-test Gram under a source-covariance error `delta`.
The raw-entry factors are replaced by their operator-norm caps. -/
def directTaylorCompressionActualReferenceTransferLoss
    (target : RealTrigPolynomial) (delta : ℝ) : ℝ :=
  let cap := target.directTaylorCompressionTargetGramEntryCap delta
  let error := target.directTaylorActualCovarianceEntryError delta 0
  cap 0 0 * error 1 1 + cap 1 1 * error 0 0 + error 0 0 * error 1 1 +
    cap 0 1 * error 1 0 + cap 1 0 * error 0 1 + error 0 1 * error 1 0

private theorem abs_directTaylorCompressionTargetGram_le_entryCap_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta) (i j : Fin 2) :
    |target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j| ≤
      target.directTaylorCompressionTargetGramEntryCap delta i j := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let C := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M
  have hC : ‖C‖ ≤ (1 + delta) ^ 2 := by
    dsimp only [C]
    exact opNorm_sourceOutputDirectTaylorCompressionCovariance_le_of_error hn e M hdelta
  rw [target.directTaylorCompressionTargetGram_apply_eq_compressionCovariance e M i j]
  change |inner ℝ (C (target.centeredTargetL2Basis i))
      (target.centeredTargetL2Basis j)| ≤ _
  calc
    |inner ℝ (C (target.centeredTargetL2Basis i))
        (target.centeredTargetL2Basis j)| ≤
        ‖C (target.centeredTargetL2Basis i)‖ *
          ‖target.centeredTargetL2Basis j‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖C‖ * ‖target.centeredTargetL2Basis i‖) *
          ‖target.centeredTargetL2Basis j‖ := by
      gcongr
      exact C.le_opNorm _
    _ ≤ ((1 + delta) ^ 2 * ‖target.centeredTargetL2Basis i‖) *
          ‖target.centeredTargetL2Basis j‖ := by
      gcongr
    _ = target.directTaylorCompressionTargetGramEntryCap delta i j := by
      rfl

/-- A raw determinant lower event transfers to the actual determinant event
after paying the explicit reverse determinant-stability loss. -/
theorem mem_targetBasisTestReferenceDetLowerEvent_of_mem_directTaylorDetLower_of_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hraw : z ∈ target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
      (d + target.directTaylorCompressionActualReferenceTransferLoss delta)) :
    z ∈ initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
      target n r d := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let raw := target.directTaylorCompressionTargetGram e M
  let actual := target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z
  let cap := target.directTaylorCompressionTargetGramEntryCap delta
  let error := target.directTaylorActualCovarianceEntryError delta 0
  have hdelta_nonneg : 0 ≤ delta := (norm_nonneg _).trans hdelta
  have herror_nonneg (i j : Fin 2) : 0 ≤ error i j := by
    dsimp only [error, directTaylorActualCovarianceEntryError]
    positivity
  have hraw' : d + target.directTaylorCompressionActualReferenceTransferLoss delta ≤ raw.det := by
    change d + target.directTaylorCompressionActualReferenceTransferLoss delta ≤
      (target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M).det at hraw
    simpa only [raw, e] using hraw
  have hentry (i j : Fin 2) : |raw i j - actual i j| ≤ error i j := by
    dsimp only [raw, actual, error, e, directTaylorActualCovarianceEntryError]
    convert target.abs_directTaylorCompressionTargetGram_sub_actualTargetGram_le_of_error
      hn z M hdelta i j using 1
    ring
  have hcap (i j : Fin 2) : |raw i j| ≤ cap i j := by
    dsimp only [raw, cap, e]
    exact target.abs_directTaylorCompressionTargetGram_le_entryCap_of_error
      hn z M hdelta i j
  have hdet : d ≤ actual.det := by
    have hstable := Matrix.det_lower_of_entrywise_abs_sub_le raw actual
      (d := d + target.directTaylorCompressionActualReferenceTransferLoss delta)
      (e00 := error 0 0) (e01 := error 0 1) (e10 := error 1 0) (e11 := error 1 1) hraw'
      (by simpa only [abs_sub_comm] using hentry 0 0)
      (by simpa only [abs_sub_comm] using hentry 0 1)
      (by simpa only [abs_sub_comm] using hentry 1 0)
      (by simpa only [abs_sub_comm] using hentry 1 1)
    dsimp only [directTaylorCompressionActualReferenceTransferLoss] at hstable
    have h00 : |raw 0 0| * error 1 1 ≤ cap 0 0 * error 1 1 := by
      exact mul_le_mul_of_nonneg_right (hcap 0 0) (herror_nonneg 1 1)
    have h11 : |raw 1 1| * error 0 0 ≤ cap 1 1 * error 0 0 := by
      exact mul_le_mul_of_nonneg_right (hcap 1 1) (herror_nonneg 0 0)
    have h01 : |raw 0 1| * error 1 0 ≤ cap 0 1 * error 1 0 := by
      exact mul_le_mul_of_nonneg_right (hcap 0 1) (herror_nonneg 1 0)
    have h10 : |raw 1 0| * error 0 1 ≤ cap 1 0 * error 0 1 := by
      exact mul_le_mul_of_nonneg_right (hcap 1 0) (herror_nonneg 0 1)
    dsimp only [cap, error, directTaylorActualCovarianceEntryError] at hstable h00 h11 h01 h10
    linarith
  exact hdet

end RealTrigPolynomial

end

end MMNNTrain
