import MMNNTrain.Scaffold.Probability.SmallBall.GaussianHilbertCovarianceFiveSmallBallEigenfamily
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveCovarianceMatrix
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveEigenvalueMargin

/-!
The explicit covariance eigenfamily for the trigonometric five-test map.

The Hermitian eigenbasis of the literal row Gram is also the eigenbasis of its
Euclidean matrix realization.  This is the deterministic bridge required by
the direct covariance small-ball route.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- Mathlib's Hermitian row-Gram eigenbasis diagonalizes its Euclidean matrix
realization with the same eigenvalues. -/
theorem sourceTrigonometricFiveOutputAnalysisRowGram_toEuclideanLin_apply_eigenvectorBasis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (i : Fin 5) :
    (sourceTrigonometricFiveOutputAnalysisRowGram e).toEuclideanLin
        ((posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvectorBasis i) =
      ((posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvalues i) •
        ((posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvectorBasis i) := by
  rw [Matrix.toLpLin_apply, ← WithLp.toLp_smul]
  congr 1
  exact Matrix.IsHermitian.mulVec_eigenvectorBasis
    (posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian i

/-- The same Hermitian eigenbasis diagonalizes the exact covariance-scaled
trigonometric test operator, with eigenvalues divided by three. -/
theorem scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_comp_adjoint_apply_eigenvectorBasis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (i : Fin 5) :
    (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e ∘ₗ
        (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e).adjoint)
        ((posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvectorBasis i) =
      ((1 / 3 : ℝ) *
        (posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvalues i) •
        ((posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvectorBasis i) := by
  rw [scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_comp_adjoint_eq_rowGram,
    LinearMap.smul_apply,
    sourceTrigonometricFiveOutputAnalysisRowGram_toEuclideanLin_apply_eigenvectorBasis]
  rw [smul_smul]

/-- The determinant threshold supplies the explicit covariance-eigenvalue
floor `delta / 1875` in the Hermitian row-Gram eigenbasis. -/
theorem scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_covarianceEigenvalue_lower_of_det_lower
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) {delta : ℝ}
    (hdet : delta ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det)
    (i : Fin 5) :
    delta / 1875 ≤ (1 / 3 : ℝ) *
      (posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvalues i := by
  have hmargin := sourceTrigonometricFiveOutputAnalysisRowGram_eigenvalue_lower_of_det_lower
    hn e hdet i
  nlinarith

/-- A literal row-Gram determinant threshold gives the fixed-environment
five-direction Gaussian small-ball bound for the measurable trigonometric
finite-test residual.  This consumes the covariance eigenfamily directly,
with no singular-value comparison premise. -/
theorem measure_sourceInitialResidualL2FiniteTestField_norm_le_of_trigonometricFiveRowGramDetLower
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) {delta sigma u : ℝ}
    (hdet : delta ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ delta / 1875) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖target.sourceInitialResidualL2FiniteTestField e trigonometricFiveTests
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let K : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e ∘ₗ
      (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e).adjoint
  have hcovariance : ∀ a b : EuclideanSpace ℝ (Fin 5),
      cov[fun z ↦ inner ℝ a
          (sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
            (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
        fun z ↦ inner ℝ b
          (sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
            (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
        inner ℝ a (K b) := by
    intro a b
    have hcovariance := covariance_sourceInitialAmplitudeOutputFiniteTests_eq_gram
      hn e trigonometricFiveTests a b
    dsimp only at hcovariance
    rw [← scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest]
      at hcovariance
    exact hcovariance
  have hfinite :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖target.sourceInitialResidualL2FiniteTestField e trigonometricFiveTests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
    simpa only [sourceInitialResidualL2FiniteTestField, sourceInitialResidualL2Field, map_add] using
      measure_norm_const_add_le_of_hilbertGaussian_eigenfamily
        (sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
          (initialResidualL2Offset e target))
        (hasGaussianLaw_sourceInitialAmplitudeOutputFiniteTests e trigonometricFiveTests)
        K hcovariance
        (fun i ↦
          (posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvectorBasis i)
        ((Matrix.IsHermitian.eigenvectorBasis
          (posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian).orthonormal)
        (fun i ↦ (1 / 3 : ℝ) *
          (posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram e).isHermitian.eigenvalues i)
        (by
          intro i
          dsimp [K]
          exact
            scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_comp_adjoint_apply_eigenvectorBasis
              e i)
        hsigma
        (by
          intro i
          exact hsigma_lower.trans
            (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_covarianceEigenvalue_lower_of_det_lower
              hn e hdet i))
  exact hfinite

/-- The preceding finite-test estimate controls the full frozen residual by
the orthonormal-test contraction. -/
theorem measure_sourceInitialResidualL2Field_norm_le_of_trigonometricFiveRowGramDetLower
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) {delta sigma u : ℝ}
    (hdet : delta ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ delta / 1875) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖target.sourceInitialResidualL2Field e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖target.sourceInitialResidualL2Field e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖target.sourceInitialResidualL2FiniteTestField e trigonometricFiveTests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} := by
        apply measure_mono
        intro z hz
        exact
          (norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal
            trigonometricFiveTests orthonormal_trigonometricFiveTests _).trans hz
    _ ≤ _ := target.measure_sourceInitialResidualL2FiniteTestField_norm_le_of_trigonometricFiveRowGramDetLower
      hn e hdet hsigma hsigma_lower

end RealTrigPolynomial

end

end MMNNTrain
