import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2FiniteTestNormConditionalFiber
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveCovarianceEigenfamily

/-!
Conditional transport of the trigonometric determinant covariance bound.

The determinant-to-covariance-eigenvalue calculation supplies each frozen
fiber; the reusable finite-test conditional kernel integrates those bounds on
the measurable row-Gram determinant event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- On an environment event with a uniform trigonometric row-Gram determinant
threshold, the measurable finite residual-test norm has the direct
covariance-eigenfamily small-ball bound. -/
theorem measure_initialization_sourceInitialResidualL2FiniteTestNorm_le_of_trigonometricFiveRowGramDetLower
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (htestMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 trigonometricFiveTests ex.2))
    {delta sigma u : ℝ} (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ delta / 1875)
    (hdet : ∀ e ∈ E, delta ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | target.sourceInitialResidualL2FiniteTestNorm
        (nonAmplitudeEnvironmentTuple n r z) trigonometricFiveTests
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact target.measure_initialization_sourceInitialResidualL2FiniteTestNorm_le_of_on_of_fiber_bound
    trigonometricFiveTests E hE htestMeasurable
    ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5)
    (fun e he ↦
      target.measure_sourceInitialResidualL2FiniteTestField_norm_le_of_trigonometricFiveRowGramDetLower
        hn e (hdet e he) hsigma hsigma_lower)

/-- The same determinant event controls the literal initialized residual
norm, using only the contraction of the five orthonormal tests. -/
theorem measure_initialization_residualL2_norm_le_of_trigonometricFiveRowGramDetLower
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (htestMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 trigonometricFiveTests ex.2))
    {delta sigma u : ℝ} (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ delta / 1875)
    (hdet : ∀ e ∈ E, delta ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | target.sourceInitialResidualL2FiniteTestNorm
          (nonAmplitudeEnvironmentTuple n r z) trigonometricFiveTests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u} := by
        apply measure_mono
        intro z hz
        change target.sourceInitialResidualL2FiniteTestNorm
          (nonAmplitudeEnvironmentTuple n r z) trigonometricFiveTests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u
        rw [sourceInitialResidualL2FiniteTestNorm_eq,
          target.sourceInitialResidualL2FiniteTestField_initialized_eq_residualL2 hn
            trigonometricFiveTests z]
        exact (norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal
          trigonometricFiveTests orthonormal_trigonometricFiveTests _).trans hz
    _ ≤ _ := target.measure_initialization_sourceInitialResidualL2FiniteTestNorm_le_of_trigonometricFiveRowGramDetLower
      hn E hE htestMeasurable hsigma hsigma_lower hdet

/-- Failure of the literal lower-residual shell is charged by the same
determinant-event complement and direct covariance small-ball factor. -/
theorem measure_compl_initializationResidualL2LowerShellEvent_le_of_trigonometricFiveRowGramDetLower
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (htestMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        target.sourceInitialResidualL2FiniteTestNorm ex.1 trigonometricFiveTests ex.2))
    {delta sigma residualFloor : ℝ} (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ delta / 1875)
    (hdet : ∀ e ∈ E, delta ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5 := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤ residualFloor} :=
      measure_mono (target.compl_initializationResidualL2LowerShellEvent_subset_norm_le residualFloor)
    _ ≤ _ := target.measure_initialization_residualL2_norm_le_of_trigonometricFiveRowGramDetLower
      hn E hE htestMeasurable hsigma hsigma_lower hdet

end RealTrigPolynomial

end

end MMNNTrain
