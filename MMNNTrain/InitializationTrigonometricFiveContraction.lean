import MMNNTrain.InitializationTrigonometricFiveFiniteMargin
import MMNNTrain.InitializationSourceOutputContraction

/-!
The uniform upper bound for the trigonometric five-test analysis operator.

This is the upper half of a prospective quantitative finite-matrix argument:
the source output map is contractive, and orthogonal testing cannot increase
its norm.  It deliberately makes no determinant-to-smallest-singular-value
claim; Mathlib currently has no theorem supplying that spectral bridge.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The five-mode trigonometric analysis of the normalized output source map
is a contraction at every nonzero width. -/
theorem norm_sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_apply_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    ‖sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e xi‖ ≤ ‖xi‖ := by
  rw [sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest]
  exact
    (norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal
      trigonometricFiveTests orthonormal_trigonometricFiveTests
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi)).trans
      (norm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_le hn e xi)

/-- After the variance normalization of the initialized amplitudes, the
five-mode trigonometric analysis has the explicit pointwise norm bound
`sqrt (1 / 3) * ||xi||`. -/
theorem norm_scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_apply_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    ‖scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e xi‖ ≤
      Real.sqrt (1 / 3 : ℝ) * ‖xi‖ := by
  rw [scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap,
    LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (norm_sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_apply_le hn e xi)
    (Real.sqrt_nonneg _)

end RealTrigPolynomial

end

end MMNNTrain
