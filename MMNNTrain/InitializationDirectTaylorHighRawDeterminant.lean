import MMNNTrain.InitializationDirectTaylorHighRawQuadratic
import MMNNTrain.TwoByTwoGramDeterminantMonotonicity

/-!
The two-coordinate direct-Taylor Gram determinant is monotone when the high
spectral sector is replaced by the uncut compression.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The raw direct-Taylor target Gram determinant dominates the high-sector determinant. -/
theorem directTaylorHighTargetGram_det_le_directTaylorCompressionTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) :
    (target.directTaylorHighTargetGram e M tau).det ≤
      (target.directTaylorCompressionTargetGram e M).det := by
  let high := target.directTaylorHighTargetGram e M tau
  let raw := target.directTaylorCompressionTargetGram e M
  have hhigh : high.PosSemidef := by
    dsimp only [high]
    rw [directTaylorHighTargetGram]
    exact Matrix.posSemidef_gram ℝ _
  have hraw : raw.PosSemidef := by
    dsimp only [raw]
    exact target.directTaylorCompressionTargetGram_posSemidef e M
  have hdifference : (raw - high).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact hraw.isHermitian.sub hhigh.isHermitian
    · intro a
      have hquadratic :=
        target.directTaylorHighTargetGram_quadratic_le_directTaylorCompressionTargetGram
          e M tau a
      rw [Matrix.sub_mulVec]
      simpa only [star_trivial, dotProduct_sub] using sub_nonneg.mpr hquadratic
  have hdet := Matrix.det_le_det_add_of_posSemidef high (raw - high) hhigh hdifference
  simpa only [high, raw, add_sub_cancel] using hdet

/-- A lower threshold for the high-sector target Gram is also one for the raw target Gram. -/
theorem directTaylorCompressionTargetGram_det_lower_of_directTaylorHighTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau d : ℝ) (hdet : d ≤ (target.directTaylorHighTargetGram e M tau).det) :
    d ≤ (target.directTaylorCompressionTargetGram e M).det :=
  hdet.trans (target.directTaylorHighTargetGram_det_le_directTaylorCompressionTargetGram e M tau)

end RealTrigPolynomial

end

end MMNNTrain
