import MMNNTrain.InitializationResidualShiftedLegendreTestMeasurability
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
The finite matrix form of the shifted-Legendre residual-test small-ball
margin.

For the concrete deterministic test family, the finite-dimensional operator
in the conditional fifth-small-ball estimate is exactly the matrix of
measurable source-column analysis coefficients.  This module records that
reduction without asserting the positive fifth-singular-value estimate or
measurability of a singular-value event; those remain analytic certificates.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The output-component block of the measurable shifted-Legendre source
analysis matrix.  Its rows are tests and its columns are standardized initial
output-amplitude coordinates. -/
def sourceShiftedLegendreOutputAnalysisMatrix {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) : Matrix (Fin (M + 1)) (Fin n) ℝ :=
  fun j k => sourceShiftedLegendreAnalysisCoefficient e none j k

/-- The finite Euclidean operator represented by the output analysis matrix. -/
noncomputable def sourceShiftedLegendreOutputAnalysisEuclideanLinearMap {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin (M + 1)) :=
  (EuclideanSpace.equiv (Fin (M + 1)) ℝ).symm.toLinearMap.comp
    ((Matrix.toLin' (sourceShiftedLegendreOutputAnalysisMatrix (M := M) e)).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap)

/-- Coordinate formula for the concrete finite output-analysis operator. -/
theorem sourceShiftedLegendreOutputAnalysisEuclideanLinearMap_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (j : Fin (M + 1)) :
    sourceShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e xi j =
      ∑ k, sourceShiftedLegendreAnalysisCoefficient e none j k * xi k := by
  change (Matrix.toLin' (sourceShiftedLegendreOutputAnalysisMatrix (M := M) e)
    ((EuclideanSpace.equiv (Fin n) ℝ) xi)) j = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, sourceShiftedLegendreOutputAnalysisMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rfl

/-- The finite analysis matrix is exactly the output-test postcomposition of
the standardized source-amplitude Hilbert map. -/
theorem sourceShiftedLegendreOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    sourceShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e =
      ((sourceInitialAmplitudeOutputFiniteTestPostcompose (shiftedLegendreTests M)).comp
        (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap := by
  apply LinearMap.ext
  intro xi
  ext j
  change sourceShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e xi j =
    sourceInitialAmplitudeOutputFiniteTestPostcompose (shiftedLegendreTests M)
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi) j
  rw [sourceShiftedLegendreOutputAnalysisEuclideanLinearMap_apply,
    sourceInitialAmplitudeOutputFiniteTestPostcompose_apply]
  change (∑ k, sourceShiftedLegendreAnalysisCoefficient e none j k * xi k) =
    inner ℝ (shiftedLegendreTestL2 j)
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi)
  rw [inner_shiftedLegendreTestL2_sourceInitialAmplitudeOutput_eq_analysis]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

/-- The covariance-normalized finite matrix operator used by the fifth
small-ball estimate. -/
noncomputable def scaledSourceShiftedLegendreOutputAnalysisEuclideanLinearMap
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin (M + 1)) :=
  Real.sqrt (1 / 3 : ℝ) •
    sourceShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e

/-- The scaled finite coefficient matrix is definitionally the covariance
operator appearing in the conditional residual small-ball theorem. -/
theorem scaledSourceShiftedLegendreOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    scaledSourceShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e =
      (Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose (shiftedLegendreTests M)).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap := by
  rw [scaledSourceShiftedLegendreOutputAnalysisEuclideanLinearMap,
    sourceShiftedLegendreOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest]
  rfl

/-- The concrete output-analysis matrix is measurable as a finite tuple of
the previously measurable source-column integral coefficients. -/
theorem measurable_sourceShiftedLegendreOutputAnalysisMatrix_asFunction
    {n r M : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      fun j : Fin (M + 1) => fun k : Fin n =>
        sourceShiftedLegendreOutputAnalysisMatrix (M := M) e j k) := by
  exact measurable_pi_lambda _ fun j =>
    measurable_pi_lambda _ fun k =>
      measurable_sourceShiftedLegendreAnalysisCoefficient none j k

/-- The literal initialized lower-residual shell bound for the concrete
shifted-Legendre tests.  Its singular-value premise is now a wholly finite
matrix operator; orthonormality of the concrete tests and the analytic margin
event remain explicit obligations. -/
theorem measure_compl_initializationResidualL2LowerShellEvent_le_of_shiftedLegendreFiniteMargin
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (htests : Orthonormal ℝ (shiftedLegendreTests M))
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {sigma residualFloor : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      (scaledSourceShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5 := by
  apply target.measure_compl_initializationResidualL2LowerShellEvent_le_of_on_of_orthonormal_finiteTests
    hn (shiftedLegendreTests M) htests E hE
    (measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_shiftedLegendreTests
      (M := M) target)
    hsigma
  intro e he
  rw [← scaledSourceShiftedLegendreOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest]
  exact hsingular e he

end RealTrigPolynomial

end

end MMNNTrain
