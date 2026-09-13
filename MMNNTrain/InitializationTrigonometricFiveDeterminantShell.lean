import MMNNTrain.InitializationTrigonometricFiveFullEntryShell
import MMNNTrain.InitializationTrigonometricFiveGramMeasurability

/-!
The full-entry trigonometric residual ledger on a concrete row-Gram
determinant event.  The remaining analytic condition is the displayed
pointwise conversion from that determinant threshold to a fifth singular
value margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- A determinant threshold together with a pointwise determinant-to-margin
conversion supplies the full-entry trigonometric lower-residual ledger. -/
theorem initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveRowGramDetMargin
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H δ : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {sigma residualFloor : ℝ} (hn : n ≠ 0) (hsigma : 0 < sigma)
    (hdetMargin : ∀ e : NonAmplitudeEnvironment n r,
      δ ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det →
        sigma ≤ LinearMap.singularValues
          (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) 4) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) δ)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor) := by
  apply target.initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveFiniteMargin
    B A W H hB hA hW hH
    (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) δ)
    (measurableSet_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent δ)
    hn hsigma
  intro e he
  exact hdetMargin e he

end RealTrigPolynomial

end

end MMNNTrain
