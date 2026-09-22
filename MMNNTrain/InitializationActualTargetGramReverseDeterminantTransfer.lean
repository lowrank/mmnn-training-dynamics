import MMNNTrain.InitializationActualTargetGramDeterminantTransfer

/-!
The reverse, pathwise determinant transfer needed when the raw direct-Taylor
Gram is the event being estimated.  The existing stability lemma is oriented
from a reference matrix to the raw Gram; this module applies the same exact
`2 x 2` expansion with the raw Gram as the reference matrix.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- A raw direct-Taylor determinant lower bound transfers to the literal
initialized target Gram under four entrywise errors. -/
theorem actualTargetGram_det_lower_of_directTaylor_and_entrywise_error
    (target : RealTrigPolynomial) {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    {d e00 e01 e10 e11 : ℝ}
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (h00 :
      |target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z 0 0 -
          target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M 0 0| ≤ e00)
    (h01 :
      |target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z 0 1 -
          target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M 0 1| ≤ e01)
    (h10 :
      |target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z 1 0 -
          target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M 1 0| ≤ e10)
    (h11 :
      |target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z 1 1 -
          target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M 1 1| ≤ e11) :
    d -
        (|(target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
            0 0| * e11 +
          |(target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
            1 1| * e00 + e00 * e11 +
          |(target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
            0 1| * e10 +
          |(target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
            1 0| * e01 + e01 * e10) ≤
      (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z).det := by
  exact Matrix.det_lower_of_entrywise_abs_sub_le
    (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
    (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z)
    hdet h00 h01 h10 h11

/-- The source-map approximation gives the four entrywise hypotheses for the
reverse transfer, with no probabilistic or reference-matrix assumption. -/
theorem actualTargetGram_det_lower_of_directTaylor_and_source_error
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det) :
    d -
        (|(target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
            0 0| * target.directTaylorActualCovarianceEntryError delta 0 1 1 +
          |(target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
            1 1| * target.directTaylorActualCovarianceEntryError delta 0 0 0 +
          target.directTaylorActualCovarianceEntryError delta 0 0 0 *
            target.directTaylorActualCovarianceEntryError delta 0 1 1 +
          |(target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
            0 1| * target.directTaylorActualCovarianceEntryError delta 0 1 0 +
          |(target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M)
            1 0| * target.directTaylorActualCovarianceEntryError delta 0 0 1 +
          target.directTaylorActualCovarianceEntryError delta 0 0 1 *
            target.directTaylorActualCovarianceEntryError delta 0 1 0) ≤
      (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z).det := by
  have hentry (i j : Fin 2) :
      |target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j -
          target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M i j| ≤
        target.directTaylorActualCovarianceEntryError delta 0 i j := by
    have hsource := target.abs_directTaylorCompressionTargetGram_sub_actualTargetGram_le_of_error
      hn z M hdelta i j
    rw [abs_sub_comm]
    simpa only [directTaylorActualCovarianceEntryError, zero_add] using hsource
  exact target.actualTargetGram_det_lower_of_directTaylor_and_entrywise_error z M hdet
    (hentry 0 0) (hentry 0 1) (hentry 1 0) (hentry 1 1)

end RealTrigPolynomial

end

end MMNNTrain
