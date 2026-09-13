import MMNNTrain.InitializationFirstKickLowerResidualPL
import MMNNTrain.InitializationTrigonometricFiveFiniteMargin

/-!
The full-entry probability ledger specialized to the trigonometric five-test
residual shell.  This removes the generic test-family assumptions from that
ledger; the measurable environment event and its positive fifth margin remain
the only residual-shell inputs.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- The full-entry/lower-residual-shell probability ledger specialized to the
explicit trigonometric five-test matrix. -/
theorem initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveFiniteMargin
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {sigma residualFloor : ℝ} (hn : n ≠ 0) (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) 4) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor) := by
  apply target.initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_on_of_orthonormal_finiteTests
    B A W H hB hA hW hH trigonometricFiveTests orthonormal_trigonometricFiveTests E hE
    (measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_trigonometricFiveTests target)
    hn hsigma
  intro e he
  rw [← scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest]
  exact hsingular e he

end RealTrigPolynomial

end

end MMNNTrain
