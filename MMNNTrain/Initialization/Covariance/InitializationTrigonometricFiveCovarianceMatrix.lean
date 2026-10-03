import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveGramRank
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
The Euclidean matrix realization of the trigonometric five-test covariance.

This identifies the concrete source-analysis map with Mathlib's canonical
matrix map, so its adjoint and row Gram can be handled without introducing a
second coordinate convention.  Quantitative small-ball use of this identity
is left to subsequent modules.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The five-test source-analysis map is the canonical Euclidean map of its
literal coefficient matrix. -/
theorem sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_toEuclideanLin
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e =
      (sourceTrigonometricFiveOutputAnalysisMatrix e).toEuclideanLin := by
  rfl

/-- The covariance-scaled five-test map is the corresponding scalar multiple
of the canonical Euclidean matrix map. -/
theorem scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_smul_toEuclideanLin
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e =
      Real.sqrt (1 / 3 : ℝ) •
        (sourceTrigonometricFiveOutputAnalysisMatrix e).toEuclideanLin := by
  rw [scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap,
    sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_toEuclideanLin]

/-- Before covariance scaling, the source analysis followed by its adjoint is
exactly the Euclidean realization of the literal row Gram. -/
theorem sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_comp_adjoint_eq_rowGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e ∘ₗ
        (sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e).adjoint =
      (sourceTrigonometricFiveOutputAnalysisRowGram e).toEuclideanLin := by
  rw [sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_toEuclideanLin,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← Matrix.toLpLin_mul]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← sourceTrigonometricFiveOutputAnalysisRowGram_eq_matrix_mul_transpose]

/-- After the exact variance normalization, the five-test covariance operator
is one third of the Euclidean row-Gram operator. -/
theorem scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_comp_adjoint_eq_rowGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e ∘ₗ
        (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e).adjoint =
      (1 / 3 : ℝ) • (sourceTrigonometricFiveOutputAnalysisRowGram e).toEuclideanLin := by
  let s : ℝ := Real.sqrt (1 / 3 : ℝ)
  let T := sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e
  have hs : s * s = 1 / 3 := by
    dsimp [s]
    rw [Real.mul_self_sqrt]
    norm_num
  rw [scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap]
  change (s • T) ∘ₗ (s • T).adjoint = _
  calc
    (s • T) ∘ₗ (s • T).adjoint = (s * s) • (T ∘ₗ T.adjoint) := by
      ext x
      simp [LinearMap.comp_apply, mul_smul]
    _ = (1 / 3 : ℝ) • (sourceTrigonometricFiveOutputAnalysisRowGram e).toEuclideanLin := by
      rw [hs]
      exact congrArg ((1 / 3 : ℝ) • ·)
        (sourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_comp_adjoint_eq_rowGram e)

/-- The actual standardized five-test source output has the displayed row-Gram
operator as its covariance, with no coordinate-basis specialization. -/
theorem covariance_sourceInitialAmplitudeOutput_trigonometricFiveTests_eq_rowGram_operator
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (a b : EuclideanSpace ℝ (Fin 5)) :
    cov[fun z ↦
      inner ℝ a
        (sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
      fun z ↦
        inner ℝ b
          (sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
            (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
      inner ℝ a
        (((1 / 3 : ℝ) • (sourceTrigonometricFiveOutputAnalysisRowGram e).toEuclideanLin) b) := by
  have hcov := covariance_sourceInitialAmplitudeOutputFiniteTests_eq_gram
    hn e trigonometricFiveTests a b
  dsimp only at hcov
  rw [← scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest] at hcov
  rw [scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_comp_adjoint_eq_rowGram] at hcov
  exact hcov

/-- The literal covariance of two trigonometric residual-test coordinates is
the corresponding entry of the row Gram, with the exact factor `1 / 3`. -/
theorem covariance_sourceInitialAmplitudeOutput_trigonometricFiveTests_eq_one_third_rowGram
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (i j : Fin 5) :
    cov[fun z ↦
      sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
        (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) i,
      fun z ↦
        sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) j;
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
      (1 / 3 : ℝ) * sourceTrigonometricFiveOutputAnalysisRowGram e i j := by
  let a : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.basisFun (Fin 5) ℝ i
  let b : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.basisFun (Fin 5) ℝ j
  have hcov := covariance_sourceInitialAmplitudeOutputFiniteTests_eq_gram
    hn e trigonometricFiveTests a b
  dsimp only at hcov
  rw [← scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_eq_outputFiniteTest] at hcov
  rw [scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_comp_adjoint_eq_rowGram] at hcov
  calc
    cov[fun z ↦
        sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) i,
      fun z ↦
        sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) j;
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
        inner ℝ a
          (((1 / 3 : ℝ) • (sourceTrigonometricFiveOutputAnalysisRowGram e).toEuclideanLin) b) :=
      by simpa only [a, b, EuclideanSpace.basisFun_inner] using hcov
    _ = (1 / 3 : ℝ) * sourceTrigonometricFiveOutputAnalysisRowGram e i j := by
      change inner ℝ (EuclideanSpace.basisFun (Fin 5) ℝ i)
          ((1 / 3 : ℝ) • (sourceTrigonometricFiveOutputAnalysisRowGram e).toEuclideanLin
            (EuclideanSpace.basisFun (Fin 5) ℝ j)) = _
      rw [real_inner_smul_right, EuclideanSpace.basisFun_inner]
      rw [EuclideanSpace.basisFun_apply, Matrix.ofLp_toLpLin,
        PiLp.ofLp_single, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
        Matrix.mulVec_single_one]
      rfl

end RealTrigPolynomial

end

end MMNNTrain
