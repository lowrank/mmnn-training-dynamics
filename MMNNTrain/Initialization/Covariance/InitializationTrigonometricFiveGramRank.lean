import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveGramMeasurability
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Rank consequences of a positive trigonometric row-Gram determinant.

This is a pointwise finite-dimensional fact.  It does not provide a uniform
determinant threshold or a probability estimate for that threshold.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The explicitly defined row Gram is the matrix product of the finite
trigonometric analysis matrix with its transpose. -/
theorem sourceTrigonometricFiveOutputAnalysisRowGram_eq_matrix_mul_transpose
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    sourceTrigonometricFiveOutputAnalysisRowGram e =
      sourceTrigonometricFiveOutputAnalysisMatrix e *
        (sourceTrigonometricFiveOutputAnalysisMatrix e).transpose := by
  ext i j
  simp only [sourceTrigonometricFiveOutputAnalysisRowGram,
    sourceTrigonometricFiveOutputAnalysisMatrix, Matrix.mul_apply,
    Matrix.transpose_apply]

/-- A positive row-Gram determinant forces the trigonometric analysis matrix
to have its maximal five-dimensional row rank. -/
theorem sourceTrigonometricFiveOutputAnalysisMatrix_rank_eq_five_of_rowGram_det_pos
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (hdet : 0 < (sourceTrigonometricFiveOutputAnalysisRowGram e).det) :
    (sourceTrigonometricFiveOutputAnalysisMatrix e).rank = 5 := by
  have hne : (sourceTrigonometricFiveOutputAnalysisRowGram e).det ≠ 0 :=
    ne_of_gt hdet
  have hgramrank : (sourceTrigonometricFiveOutputAnalysisRowGram e).rank = 5 := by
    simpa using Matrix.rank_of_det_ne_zero hne
  rw [sourceTrigonometricFiveOutputAnalysisRowGram_eq_matrix_mul_transpose,
    Matrix.rank_self_mul_transpose] at hgramrank
  exact hgramrank

/-- A positive row-Gram determinant makes the finite trigonometric analysis
operator onto its five-dimensional Euclidean codomain. -/
theorem surjective_sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_of_rowGram_det_pos
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (hdet : 0 < (sourceTrigonometricFiveOutputAnalysisRowGram e).det) :
    Function.Surjective (sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) := by
  let C : Matrix (Fin 5) (Fin n) ℝ := sourceTrigonometricFiveOutputAnalysisMatrix e
  have hrank : C.rank = 5 := by
    simpa only [C] using
      sourceTrigonometricFiveOutputAnalysisMatrix_rank_eq_five_of_rowGram_det_pos e hdet
  have htop : LinearMap.range (Matrix.toLin' C) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.toLin'_apply', Module.finrank_fin_fun]
    exact hrank
  have hsurj : Function.Surjective (Matrix.toLin' C) := LinearMap.range_eq_top.mp htop
  intro y
  obtain ⟨x, hx⟩ := hsurj ((EuclideanSpace.equiv (Fin 5) ℝ) y)
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm x, ?_⟩
  change (EuclideanSpace.equiv (Fin 5) ℝ).symm ((Matrix.toLin' C) x) = y
  rw [hx, (EuclideanSpace.equiv (Fin 5) ℝ).symm_apply_apply]

/-- A positive row-Gram determinant gives pointwise positivity of the fifth
singular value of the covariance-scaled trigonometric analysis operator. -/
theorem scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_singularValue_four_pos_of_rowGram_det_pos
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (hdet : 0 < (sourceTrigonometricFiveOutputAnalysisRowGram e).det) :
    0 < LinearMap.singularValues
      (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) 4 := by
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
  have hsurj : Function.Surjective
      (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) := by
    have hscale : Real.sqrt (1 / 3 : ℝ) ≠ 0 := ne_of_gt (by positivity)
    intro y
    obtain ⟨x, hx⟩ :=
      surjective_sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_of_rowGram_det_pos
        e hdet y
    refine ⟨(Real.sqrt (1 / 3 : ℝ))⁻¹ • x, ?_⟩
    change Real.sqrt (1 / 3 : ℝ) •
      sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e
        ((Real.sqrt (1 / 3 : ℝ))⁻¹ • x) = y
    rw [map_smul, smul_smul, mul_inv_cancel₀ hscale, one_smul, hx]
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin]
  norm_num

/-- On a strictly positive determinant threshold event, the fifth singular
value is pointwise positive.  Uniform positivity still requires a separate
quantitative estimate. -/
theorem scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_singularValue_four_pos_on_rowGramDetEvent
    {n r : ℕ} (δ : ℝ) (hδ : 0 < δ) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
      (n := n) (r := r) δ) :
    0 < LinearMap.singularValues
      (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) 4 := by
  apply
    scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_singularValue_four_pos_of_rowGram_det_pos
      e
  exact lt_of_lt_of_le hδ he

end RealTrigPolynomial

end

end MMNNTrain
