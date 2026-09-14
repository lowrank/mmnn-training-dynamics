import MMNNTrain.TargetDirectTaylorCompressionGram

/-!
Qualitative nondegeneracy facts for the raw two-coordinate direct-Taylor
target Gram.  They expose the exact deterministic input required by a
positive lower-tail threshold, without asserting an analytic probability bound.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The raw direct-Taylor target Gram is positive definite exactly when its
two adjoint target vectors are linearly independent. -/
theorem directTaylorCompressionTargetGram_posDef_iff_linearIndependent
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) :
    (target.directTaylorCompressionTargetGram e M).PosDef ↔
      LinearIndependent ℝ (fun i ↦
        ContinuousLinearMap.adjoint
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M)
          (target.centeredTargetL2Basis i)) := by
  rw [directTaylorCompressionTargetGram]
  exact Matrix.posDef_gram_iff_linearIndependent

/-- The raw determinant is nonzero exactly when the two adjoint target
directions are linearly independent. -/
theorem directTaylorCompressionTargetGram_det_ne_zero_iff_linearIndependent
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) :
    (target.directTaylorCompressionTargetGram e M).det ≠ 0 ↔
      LinearIndependent ℝ (fun i ↦
        ContinuousLinearMap.adjoint
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M)
          (target.centeredTargetL2Basis i)) := by
  rw [directTaylorCompressionTargetGram]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent

/-- A pointwise nonzero raw determinant is strictly positive. -/
theorem directTaylorCompressionTargetGram_det_pos_of_ne_zero
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (hdet : (target.directTaylorCompressionTargetGram e M).det ≠ 0) :
    0 < (target.directTaylorCompressionTargetGram e M).det := by
  have hposDef : (target.directTaylorCompressionTargetGram e M).PosDef :=
    (target.directTaylorCompressionTargetGram_posSemidef e M).posDef_iff_det_ne_zero.mpr hdet
  exact hposDef.det_pos

/-- The raw direct-Taylor target-Gram determinant is always nonnegative. -/
theorem directTaylorCompressionTargetGram_det_nonneg
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) :
    0 ≤ (target.directTaylorCompressionTargetGram e M).det :=
  (target.directTaylorCompressionTargetGram_posSemidef e M).det_nonneg

end RealTrigPolynomial

end

end MMNNTrain
