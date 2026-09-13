import MMNNTrain.InitializationNormalizedShiftedLegendreResidualTests
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Finite residual-margin operator for the normalized shifted-Legendre family.

This is the matrix form of the test family intended for the eventual Bessel
transfer.  The normalization is included in every matrix row, so a future
orthonormality proof and fifth-margin estimate refer to the same operator.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The normalized output residual-test analysis matrix. -/
def normalizedShiftedLegendreOutputAnalysisMatrix {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) : Matrix (Fin (M + 1)) (Fin n) ℝ :=
  fun j k ↦ shiftedLegendreNormalization j *
    sourceShiftedLegendreAnalysisCoefficient e none j k

/-- The finite Euclidean operator represented by the normalized output
analysis matrix. -/
noncomputable def normalizedShiftedLegendreOutputAnalysisEuclideanLinearMap {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin (M + 1)) :=
  (EuclideanSpace.equiv (Fin (M + 1)) ℝ).symm.toLinearMap.comp
    ((Matrix.toLin' (normalizedShiftedLegendreOutputAnalysisMatrix (M := M) e)).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap)

/-- Coordinate formula for the normalized finite output-analysis operator. -/
theorem normalizedShiftedLegendreOutputAnalysisEuclideanLinearMap_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (j : Fin (M + 1)) :
    normalizedShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e xi j =
      ∑ k, shiftedLegendreNormalization j *
        sourceShiftedLegendreAnalysisCoefficient e none j k * xi k := by
  change (Matrix.toLin' (normalizedShiftedLegendreOutputAnalysisMatrix (M := M) e)
    ((EuclideanSpace.equiv (Fin n) ℝ) xi)) j = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, normalizedShiftedLegendreOutputAnalysisMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rfl

/-- The normalized finite analysis matrix is exactly the normalized
shifted-Legendre postcomposition of the source-output map. -/
theorem normalizedShiftedLegendreOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    normalizedShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e =
      ((sourceInitialAmplitudeOutputFiniteTestPostcompose (normalizedShiftedLegendreTests M)).comp
        (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap := by
  apply LinearMap.ext
  intro xi
  ext j
  change normalizedShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e xi j =
    sourceInitialAmplitudeOutputFiniteTestPostcompose (normalizedShiftedLegendreTests M)
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi) j
  rw [normalizedShiftedLegendreOutputAnalysisEuclideanLinearMap_apply,
    sourceInitialAmplitudeOutputFiniteTestPostcompose_apply]
  change (∑ k, shiftedLegendreNormalization j *
      sourceShiftedLegendreAnalysisCoefficient e none j k * xi k) =
    inner ℝ (normalizedShiftedLegendreTestL2 j)
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi)
  rw [normalizedShiftedLegendreTestL2, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  rw [inner_shiftedLegendreTestL2_sourceInitialAmplitudeOutput_eq_analysis,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The covariance-normalized matrix operator for the normalized test family. -/
noncomputable def scaledNormalizedShiftedLegendreOutputAnalysisEuclideanLinearMap
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin (M + 1)) :=
  Real.sqrt (1 / 3 : ℝ) •
    normalizedShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e

/-- The scaled normalized coefficient matrix is the covariance operator in
the normalized finite-test residual small-ball theorem. -/
theorem scaledNormalizedShiftedLegendreOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    scaledNormalizedShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e =
      (Real.sqrt (1 / 3 : ℝ) •
        (sourceInitialAmplitudeOutputFiniteTestPostcompose (normalizedShiftedLegendreTests M)).comp
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)).toLinearMap := by
  rw [scaledNormalizedShiftedLegendreOutputAnalysisEuclideanLinearMap,
    normalizedShiftedLegendreOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest]
  rfl

/-- The normalized output-analysis coefficient matrix is measurable as a
finite tuple of its measurable scalar entries. -/
theorem measurable_normalizedShiftedLegendreOutputAnalysisMatrix_asFunction
    {n r M : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      fun j : Fin (M + 1) ↦ fun k : Fin n ↦
        normalizedShiftedLegendreOutputAnalysisMatrix (M := M) e j k) := by
  exact measurable_pi_lambda _ fun j ↦
    measurable_pi_lambda _ fun k ↦
      measurable_const.mul (measurable_sourceShiftedLegendreAnalysisCoefficient none j k)

/-- The initialized lower-residual shell bound specialized to the normalized
shifted-Legendre tests and their finite matrix fifth-margin condition. -/
theorem measure_compl_initializationResidualL2LowerShellEvent_le_of_normalizedShiftedLegendreFiniteMargin
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (htests : Orthonormal ℝ (normalizedShiftedLegendreTests M))
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {sigma residualFloor : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      (scaledNormalizedShiftedLegendreOutputAnalysisEuclideanLinearMap (M := M) e) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5 := by
  apply target.measure_compl_initializationResidualL2LowerShellEvent_le_of_on_of_orthonormal_finiteTests
    hn (normalizedShiftedLegendreTests M) htests E hE
    (measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_normalizedShiftedLegendreTests
      (M := M) target)
    hsigma
  intro e he
  rw [← scaledNormalizedShiftedLegendreOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest]
  exact hsingular e he

end RealTrigPolynomial

end

end MMNNTrain
