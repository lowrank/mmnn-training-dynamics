import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveTestMeasurability
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
The finite matrix form of the trigonometric five-test residual margin.

The orthonormal Fourier test family and the measurable residual-test norm are
already available.  This module identifies the operator in the conditional
fifth-small-ball theorem with its literal finite `5 × n` source-column
analysis matrix.  It leaves a positive margin on a measurable environment
event as an analytic input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The output-component block of the five-mode trigonometric source analysis
matrix. -/
def sourceTrigonometricFiveOutputAnalysisMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) : Matrix (Fin 5) (Fin n) ℝ :=
  fun j k ↦ sourceTrigonometricFiveAnalysisCoefficient e j k

/-- The finite Euclidean operator represented by the trigonometric output
analysis matrix. -/
noncomputable def sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm.toLinearMap.comp
    ((Matrix.toLin' (sourceTrigonometricFiveOutputAnalysisMatrix e)).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap)

/-- Coordinate formula for the finite trigonometric output-analysis operator. -/
theorem sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e xi j =
      ∑ k, sourceTrigonometricFiveAnalysisCoefficient e j k * xi k := by
  change (Matrix.toLin' (sourceTrigonometricFiveOutputAnalysisMatrix e)
    ((EuclideanSpace.equiv (Fin n) ℝ) xi)) j = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, sourceTrigonometricFiveOutputAnalysisMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rfl

/-- The concrete five-mode analysis matrix is exactly the output-test
postcomposition of the standardized source-amplitude map. -/
theorem sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e =
      ((sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests).comp
        (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap := by
  apply LinearMap.ext
  intro xi
  ext j
  change sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e xi j =
    sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi) j
  rw [sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_apply,
    sourceInitialAmplitudeOutputFiniteTestPostcompose_apply]
  change (∑ k, sourceTrigonometricFiveAnalysisCoefficient e j k * xi k) =
    inner ℝ (trigonometricFiveTestL2 j)
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi)
  rw [inner_trigonometricFiveTestL2_sourceInitialAmplitudeOutput_eq_analysis]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

/-- The covariance-normalized trigonometric matrix operator used by the
fifth small-ball estimate. -/
noncomputable def scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  Real.sqrt (1 / 3 : ℝ) • sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e

/-- The scaled finite trigonometric coefficient matrix is the covariance
operator appearing in the conditional residual small-ball theorem. -/
theorem scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e =
      (Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap := by
  rw [scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap,
    sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest]
  rfl

/-- The finite trigonometric output-analysis matrix is jointly measurable as
a finite tuple of its source-column integral coefficients. -/
theorem measurable_sourceTrigonometricFiveOutputAnalysisMatrix_asFunction
    {n r : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      fun j : Fin 5 ↦ fun k : Fin n ↦
        sourceTrigonometricFiveOutputAnalysisMatrix e j k) := by
  exact measurable_pi_lambda _ fun j ↦
    measurable_pi_lambda _ fun k ↦
      measurable_sourceTrigonometricFiveAnalysisCoefficient j k

/-- The initialized lower-residual shell bound specialized to the
trigonometric five tests and their finite matrix fifth-margin condition. -/
theorem measure_compl_initializationResidualL2LowerShellEvent_le_of_trigonometricFiveFiniteMargin
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {sigma residualFloor : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5 := by
  apply target.measure_compl_initializationResidualL2LowerShellEvent_le_of_on_of_orthonormal_finiteTests
    hn trigonometricFiveTests orthonormal_trigonometricFiveTests E hE
    (measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_trigonometricFiveTests target)
    hsigma
  intro e he
  rw [← scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest]
  exact hsingular e he

end RealTrigPolynomial

end

end MMNNTrain
