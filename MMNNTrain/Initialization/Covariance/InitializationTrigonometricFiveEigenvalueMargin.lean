import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveCoefficientBounds

/-!
The explicit row-Gram eigenvalue margin for the trigonometric residual tests.

This converts the measurable determinant threshold into a quantitative lower
bound for the five finite row-Gram eigenvalues.  A subsequent covariance or
singular-value interface is still required to consume this bound.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- On a positive determinant threshold, every eigenvalue of the concrete
trigonometric row Gram is at least `delta / 625`. -/
theorem sourceTrigonometricFiveOutputAnalysisRowGram_eigenvalue_lower_of_det_lower
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) {delta : ℝ}
    (hdet : delta ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det)
    (i : Fin 5) :
    delta / 625 ≤
      (posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvalues i := by
  have hmargin := Matrix.eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (sourceTrigonometricFiveOutputAnalysisRowGram e)
    (posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e)
    hdet (trace_sourceTrigonometricFiveOutputAnalysisRowGram_le_five hn e) (by norm_num) i
  norm_num at hmargin ⊢
  exact hmargin

end RealTrigPolynomial

end

end MMNNTrain
