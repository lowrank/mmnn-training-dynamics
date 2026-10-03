import MMNNTrain.Model.Target.TargetHighGramCoordinates

/-!
Standard finite-dimensional Gram facts for the direct-Taylor high target
matrix.  These are deterministic linear-algebra equivalences only.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The direct-Taylor high target matrix is positive semidefinite. -/
theorem directTaylorHighTargetGram_posSemidef
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (τ : ℝ) :
    (target.directTaylorHighTargetGram e M τ).PosSemidef := by
  rw [directTaylorHighTargetGram]
  exact Matrix.posSemidef_gram ℝ _

/-- The direct-Taylor high target matrix is positive definite exactly when
its two adjoint high-map target vectors are linearly independent. -/
theorem directTaylorHighTargetGram_posDef_iff_linearIndependent
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (τ : ℝ) :
    (target.directTaylorHighTargetGram e M τ).PosDef ↔
      LinearIndependent ℝ (fun i ↦
        ContinuousLinearMap.adjoint
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ)
          (target.centeredTargetL2Basis i)) := by
  rw [directTaylorHighTargetGram]
  exact Matrix.posDef_gram_iff_linearIndependent

/-- The direct-Taylor high target Gram determinant is nonzero exactly when
its two adjoint high-map target vectors are linearly independent. -/
theorem directTaylorHighTargetGram_det_ne_zero_iff_linearIndependent
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (τ : ℝ) :
    (target.directTaylorHighTargetGram e M τ).det ≠ 0 ↔
      LinearIndependent ℝ (fun i ↦
        ContinuousLinearMap.adjoint
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ)
          (target.centeredTargetL2Basis i)) := by
  rw [directTaylorHighTargetGram]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent

/-- A nonzero determinant of the positive-semidefinite high target Gram is
strictly positive.  This is qualitative and supplies no uniform lower constant. -/
theorem directTaylorHighTargetGram_det_pos_of_ne_zero
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (τ : ℝ) (hdet : (target.directTaylorHighTargetGram e M τ).det ≠ 0) :
    0 < (target.directTaylorHighTargetGram e M τ).det := by
  have hposDef : (target.directTaylorHighTargetGram e M τ).PosDef :=
    (target.directTaylorHighTargetGram_posSemidef e M τ).posDef_iff_det_ne_zero.mpr hdet
  exact hposDef.det_pos

end RealTrigPolynomial

end

end MMNNTrain
