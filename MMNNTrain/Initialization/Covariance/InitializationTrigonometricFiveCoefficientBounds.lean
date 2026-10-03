import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveGramRank
import MMNNTrain.Model.Operators.OuterCovarianceUpperBound

/-!
Uniform entry bounds for the concrete trigonometric source-analysis matrix.

Each source column is a normalized bounded outer sine feature.  The resulting
coefficient bound is the elementary compact-range input for any later
determinant or continuity argument.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Every trigonometric analysis coefficient of one normalized output source
column has absolute value at most `1 / sqrt n`. -/
theorem abs_sourceTrigonometricFiveAnalysisCoefficient_le_inv_sqrt
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (j : Fin 5) (k : Fin n) :
    |sourceTrigonometricFiveAnalysisCoefficient e j k| ≤ (Real.sqrt (n : ℝ))⁻¹ := by
  rw [← inner_trigonometricFiveTestL2_sourceInitialAmplitudeOutput_basisFun_eq_analysisCoefficient]
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_basisFun]
  have htest : ‖trigonometricFiveTestL2 j‖ = 1 := by
    simpa [trigonometricFiveTests] using orthonormal_trigonometricFiveTests.norm_eq_one j
  calc
    |inner ℝ (trigonometricFiveTestL2 j)
        ((Real.sqrt (n : ℝ))⁻¹ • outerFeatureL2
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k)| ≤
        ‖trigonometricFiveTestL2 j‖ * ‖(Real.sqrt (n : ℝ))⁻¹ • outerFeatureL2
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k‖ :=
      abs_real_inner_le_norm _ _
    _ = (Real.sqrt (n : ℝ))⁻¹ * ‖outerFeatureL2
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k‖ := by
      rw [htest, one_mul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    _ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (norm_outerFeatureL2_le_one _ _ _)

/-- Every diagonal entry of the trigonometric row Gram is at most one.  This
is the exact row-energy upper bound accompanying a future determinant lower
bound. -/
theorem sourceTrigonometricFiveOutputAnalysisRowGram_diagonal_le_one
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (j : Fin 5) :
    sourceTrigonometricFiveOutputAnalysisRowGram e j j ≤ 1 := by
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hterm (k : Fin n) :
      sourceTrigonometricFiveAnalysisCoefficient e j k *
          sourceTrigonometricFiveAnalysisCoefficient e j k ≤ (n : ℝ)⁻¹ := by
    calc
      sourceTrigonometricFiveAnalysisCoefficient e j k *
          sourceTrigonometricFiveAnalysisCoefficient e j k =
          |sourceTrigonometricFiveAnalysisCoefficient e j k| ^ 2 := by
            rw [sq_abs]
            ring
      _ ≤ ((Real.sqrt (n : ℝ))⁻¹) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_sourceTrigonometricFiveAnalysisCoefficient_le_inv_sqrt e j k) 2
      _ = (n : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hn_real.le]
  unfold sourceTrigonometricFiveOutputAnalysisRowGram
  calc
    ∑ k, sourceTrigonometricFiveAnalysisCoefficient e j k *
        sourceTrigonometricFiveAnalysisCoefficient e j k ≤
        ∑ _ : Fin n, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * (n : ℝ)⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hn_real)

/-- The full five-mode row-Gram trace is at most five, uniformly in the
environment and nonzero width. -/
theorem trace_sourceTrigonometricFiveOutputAnalysisRowGram_le_five
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    Matrix.trace (sourceTrigonometricFiveOutputAnalysisRowGram e) ≤ 5 := by
  change (∑ j : Fin 5, sourceTrigonometricFiveOutputAnalysisRowGram e j j) ≤ 5
  calc
    ∑ j : Fin 5, sourceTrigonometricFiveOutputAnalysisRowGram e j j ≤ ∑ _ : Fin 5, 1 :=
      Finset.sum_le_sum fun j _ ↦
        sourceTrigonometricFiveOutputAnalysisRowGram_diagonal_le_one hn e j
    _ = 5 := by norm_num

/-- The literal trigonometric row Gram is positive semidefinite. -/
theorem posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    (sourceTrigonometricFiveOutputAnalysisRowGram e).PosSemidef := by
  rw [sourceTrigonometricFiveOutputAnalysisRowGram_eq_matrix_mul_transpose]
  simpa using Matrix.posSemidef_self_mul_conjTranspose
    (sourceTrigonometricFiveOutputAnalysisMatrix e)

/-- In particular the trigonometric row-Gram determinant is always
nonnegative. -/
theorem det_sourceTrigonometricFiveOutputAnalysisRowGram_nonneg
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    0 ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det :=
  (posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).det_nonneg

end RealTrigPolynomial

end

end MMNNTrain
