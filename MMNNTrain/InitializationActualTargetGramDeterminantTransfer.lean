import MMNNTrain.DirectTaylorGramDeterminantStabilityCandidate
import MMNNTrain.InitializationActualTargetGramErrorTransfer

/-!
The finite `2 x 2` determinant transfer from the literal actual target Gram
to the raw direct-Taylor target Gram.  It exposes no new probability claim.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The entrywise loss formed from actual-reference error and the exact
source-covariance direct-Taylor error. -/
def directTaylorActualCovarianceEntryError
    (target : RealTrigPolynomial) (delta epsilon : ℝ) (i j : Fin 2) : ℝ :=
  epsilon + (2 * delta + delta ^ 2) * ‖target.centeredTargetL2Basis i‖ *
    ‖target.centeredTargetL2Basis j‖

/-- An entrywise approximation of the literal actual target Gram transfers a
determinant lower bound to the raw direct-Taylor target Gram through the exact
source-map error. -/
theorem directTaylorCompressionTargetGram_det_lower_of_actualReference_and_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta epsilon d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : d ≤ A.det)
    (href : ∀ i j,
      |target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j -
          A i j| ≤ epsilon) :
    d - (|A 0 0| * target.directTaylorActualCovarianceEntryError delta epsilon 1 1 +
      |A 1 1| * target.directTaylorActualCovarianceEntryError delta epsilon 0 0 +
      target.directTaylorActualCovarianceEntryError delta epsilon 0 0 *
        target.directTaylorActualCovarianceEntryError delta epsilon 1 1 +
      |A 0 1| * target.directTaylorActualCovarianceEntryError delta epsilon 1 0 +
      |A 1 0| * target.directTaylorActualCovarianceEntryError delta epsilon 0 1 +
      target.directTaylorActualCovarianceEntryError delta epsilon 0 1 *
        target.directTaylorActualCovarianceEntryError delta epsilon 1 0) ≤
      (target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M).det := by
  have hentry (i j : Fin 2) :
      |target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j -
          A i j| ≤ target.directTaylorActualCovarianceEntryError delta epsilon i j := by
    calc
      |target.directTaylorCompressionTargetGram
          (nonAmplitudeEnvironmentTuple n r z) M i j - A i j| =
          |(target.directTaylorCompressionTargetGram
              (nonAmplitudeEnvironmentTuple n r z) M i j -
            target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j) +
            (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j -
              A i j)| := by
            congr 1
            ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (2 * delta + delta ^ 2) * ‖target.centeredTargetL2Basis i‖ *
          ‖target.centeredTargetL2Basis j‖ + epsilon :=
        add_le_add
          (target.abs_directTaylorCompressionTargetGram_sub_actualTargetGram_le_of_error
            hn z M hdelta i j)
          (href i j)
      _ = target.directTaylorActualCovarianceEntryError delta epsilon i j := by
        unfold directTaylorActualCovarianceEntryError
        ring
  exact Matrix.det_lower_of_entrywise_abs_sub_le A
    (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
    hdet (hentry 0 0) (hentry 0 1) (hentry 1 0) (hentry 1 1)

end RealTrigPolynomial

end

end MMNNTrain
