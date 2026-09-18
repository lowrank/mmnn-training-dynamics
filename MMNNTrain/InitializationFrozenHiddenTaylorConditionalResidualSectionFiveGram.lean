import MMNNTrain.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.GaussianHilbertCovarianceFiveSmallBallEigenfamily
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalResidualSectionGaussian
import MMNNTrain.InitializationTrigonometricFiveTests
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
The five-test Gram route for a literal frozen residual section.

For each fixed non-amplitude environment and continuous section, this module
expresses the trigonometric five-test covariance through one explicit `5 × n`
analysis matrix.  A determinant floor and trace ceiling for its row Gram give
the fifth-power Gaussian small-ball estimate directly.  Establishing such a
uniform determinant event is deliberately left as the remaining analytic
input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The five fixed trigonometric tests applied to the deterministic
amplitude-linear frozen residual section. -/
def frozenResidualFiveAnalysisMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    Matrix (Fin 5) (Fin n) ℝ :=
  fun j k ↦
    RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose trigonometricFiveTests
      (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
        (EuclideanSpace.basisFun (Fin n) ℝ k)) j

/-- A standard Euclidean amplitude coordinate selects exactly one normalized
frozen sine-section column. -/
theorem frozenResidualAmplitudeMap_basisFun
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (k : Fin n) :
    frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
        (EuclideanSpace.basisFun (Fin n) ℝ k) =
      (Real.sqrt (n : ℝ))⁻¹ • frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k := by
  rw [frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_apply]
  have hcoordinate : (EuclideanSpace.equiv (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [hcoordinate]
  simp [Pi.single_apply]

/-- A unit-bounded section gives the standard `n⁻¹ᐟ²` entry cap on the
five-test frozen analysis matrix. -/
theorem abs_frozenResidualFiveAnalysisMatrix_le_inv_sqrt
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) (j : Fin 5) (k : Fin n) :
    |frozenResidualFiveAnalysisMatrix e v hv j k| ≤ (Real.sqrt (n : ℝ))⁻¹ := by
  unfold frozenResidualFiveAnalysisMatrix
  rw [RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose_apply,
    frozenResidualAmplitudeMap_basisFun]
  have htest : ‖trigonometricFiveTestL2 j‖ = 1 := by
    simpa [trigonometricFiveTests] using orthonormal_trigonometricFiveTests.norm_eq_one j
  have hsection_norm : ‖frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k‖ ≤ 1 :=
    frozenHiddenTaylorConditionalSineSectionL2_norm_le_of_bound n r M e v hv (by norm_num)
      hsection k
  calc
    |inner ℝ (trigonometricFiveTestL2 j)
        ((Real.sqrt (n : ℝ))⁻¹ • frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k)| ≤
        ‖trigonometricFiveTestL2 j‖ *
          ‖(Real.sqrt (n : ℝ))⁻¹ • frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k‖ :=
      abs_real_inner_le_norm _ _
    _ = (Real.sqrt (n : ℝ))⁻¹ *
        ‖frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k‖ := by
      rw [htest, one_mul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    _ ≤ (Real.sqrt (n : ℝ))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hsection_norm
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt (n : ℝ))⁻¹ := by ring

/-- The Euclidean realization of the five-test amplitude analysis matrix. -/
noncomputable def frozenResidualFiveAnalysisMap
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (frozenResidualFiveAnalysisMatrix e v hv).toEuclideanLin

/-- The concrete matrix realization is exactly the finite-test postcomposition
of the literal amplitude-linear residual-section map. -/
theorem frozenResidualFiveAnalysisMap_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    frozenResidualFiveAnalysisMap e v hv =
      ((RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
        trigonometricFiveTests).comp
        (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv))
          .toLinearMap := by
  apply LinearMap.ext
  intro xi
  ext j
  let A := frozenResidualFiveAnalysisMatrix e v hv
  let L : InitialAmplitudeEuclideanSpace n →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
      trigonometricFiveTests).comp
      (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv)
  change (Matrix.toLin' A ((EuclideanSpace.equiv (Fin n) ℝ) xi)) j = L xi j
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec]
  nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr xi]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  change A j k * xi k = xi k * A j k
  ring

/-- The literal five-test row Gram of the frozen amplitude analysis matrix. -/
def frozenResidualFiveRowGram
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  frozenResidualFiveAnalysisMatrix e v hv *
    (frozenResidualFiveAnalysisMatrix e v hv).transpose

/-- Every diagonal row-Gram entry is at most one under a unit section cap. -/
theorem frozenResidualFiveRowGram_diagonal_le_one
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) (j : Fin 5) :
    frozenResidualFiveRowGram e v hv j j ≤ 1 := by
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hterm (k : Fin n) :
      frozenResidualFiveAnalysisMatrix e v hv j k *
          frozenResidualFiveAnalysisMatrix e v hv j k ≤ (n : ℝ)⁻¹ := by
    calc
      frozenResidualFiveAnalysisMatrix e v hv j k *
          frozenResidualFiveAnalysisMatrix e v hv j k =
          |frozenResidualFiveAnalysisMatrix e v hv j k| ^ 2 := by
            rw [sq_abs]
            ring
      _ ≤ ((Real.sqrt (n : ℝ))⁻¹) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_frozenResidualFiveAnalysisMatrix_le_inv_sqrt e v hv hsection j k) 2
      _ = (n : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hn_real.le]
  change (∑ k, frozenResidualFiveAnalysisMatrix e v hv j k *
    frozenResidualFiveAnalysisMatrix e v hv j k) ≤ 1
  calc
    ∑ k, frozenResidualFiveAnalysisMatrix e v hv j k *
        frozenResidualFiveAnalysisMatrix e v hv j k ≤
        ∑ _ : Fin n, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * (n : ℝ)⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hn_real)

/-- The unit-section five-test row Gram has trace at most five. -/
theorem trace_frozenResidualFiveRowGram_le_five
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) :
    Matrix.trace (frozenResidualFiveRowGram e v hv) ≤ 5 := by
  change (∑ j : Fin 5, frozenResidualFiveRowGram e v hv j j) ≤ 5
  calc
    ∑ j : Fin 5, frozenResidualFiveRowGram e v hv j j ≤ ∑ _ : Fin 5, 1 :=
      Finset.sum_le_sum fun j _ ↦
        frozenResidualFiveRowGram_diagonal_le_one hn e v hv hsection j
    _ = 5 := by norm_num

/-- The literal five-test row Gram is positive semidefinite. -/
theorem frozenResidualFiveRowGram_posSemidef
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    (frozenResidualFiveRowGram e v hv).PosSemidef := by
  unfold frozenResidualFiveRowGram
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose
      (frozenResidualFiveAnalysisMatrix e v hv)

/-- Before covariance normalization, the analysis map followed by its adjoint
is the Euclidean realization of the literal row Gram. -/
theorem frozenResidualFiveAnalysisMap_comp_adjoint
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    frozenResidualFiveAnalysisMap e v hv ∘ₗ (frozenResidualFiveAnalysisMap e v hv).adjoint =
      (frozenResidualFiveRowGram e v hv).toEuclideanLin := by
  rw [frozenResidualFiveAnalysisMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← Matrix.toLpLin_mul]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The covariance-scaled five-test amplitude-analysis operator. -/
noncomputable def frozenResidualFiveScaledAnalysisMap
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  Real.sqrt (1 / 3 : ℝ) •
    frozenResidualFiveAnalysisMap e v hv

/-- The scaled matrix operator is the covariance normalization of the exact
finite-test postcomposition. -/
theorem frozenResidualFiveScaledAnalysisMap_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    frozenResidualFiveScaledAnalysisMap e v hv =
      (Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          trigonometricFiveTests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv))
            .toLinearMap := by
  rw [frozenResidualFiveScaledAnalysisMap, frozenResidualFiveAnalysisMap_eq]
  rfl

/-- After the exact amplitude variance normalization, the finite-test
covariance is one third of the row-Gram operator. -/
theorem frozenResidualFiveScaledAnalysisMap_comp_adjoint
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    frozenResidualFiveScaledAnalysisMap e v hv ∘ₗ
        (frozenResidualFiveScaledAnalysisMap e v hv).adjoint =
      (1 / 3 : ℝ) •
        (frozenResidualFiveRowGram e v hv).toEuclideanLin := by
  let s : ℝ := Real.sqrt (1 / 3 : ℝ)
  let A := frozenResidualFiveAnalysisMap e v hv
  have hs : s * s = 1 / 3 := by
    dsimp [s]
    rw [Real.mul_self_sqrt]
    norm_num
  rw [frozenResidualFiveScaledAnalysisMap]
  change (s • A) ∘ₗ (s • A).adjoint = _
  calc
    (s • A) ∘ₗ (s • A).adjoint = (s * s) • (A ∘ₗ A.adjoint) := by
      ext x
      simp [LinearMap.comp_apply, mul_smul]
    _ = (1 / 3 : ℝ) •
        (frozenResidualFiveRowGram e v hv).toEuclideanLin := by
      rw [hs]
      exact congrArg ((1 / 3 : ℝ) • ·)
        (frozenResidualFiveAnalysisMap_comp_adjoint e v hv)

/-- The Hermitian row-Gram eigenbasis diagonalizes its Euclidean realization. -/
theorem frozenResidualFiveRowGram_eigenvector
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) (i : Fin 5) :
    (frozenResidualFiveRowGram e v hv).toEuclideanLin
        ((frozenResidualFiveRowGram_posSemidef e v hv)
          .isHermitian.eigenvectorBasis i) =
      ((frozenResidualFiveRowGram_posSemidef e v hv)
        .isHermitian.eigenvalues i) •
        ((frozenResidualFiveRowGram_posSemidef e v hv)
          .isHermitian.eigenvectorBasis i) := by
  rw [Matrix.toLpLin_apply, ← WithLp.toLp_smul]
  congr 1
  exact Matrix.IsHermitian.mulVec_eigenvectorBasis
    (frozenResidualFiveRowGram_posSemidef e v hv).isHermitian i

/-- The covariance-scaled operator has the row-Gram eigenbasis with each
eigenvalue divided by three. -/
theorem frozenResidualFiveScaledAnalysisMap_eigenvector
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) (i : Fin 5) :
    (frozenResidualFiveScaledAnalysisMap e v hv ∘ₗ
        (frozenResidualFiveScaledAnalysisMap e v hv).adjoint)
        ((frozenResidualFiveRowGram_posSemidef e v hv)
          .isHermitian.eigenvectorBasis i) =
      ((1 / 3 : ℝ) *
        (frozenResidualFiveRowGram_posSemidef e v hv)
          .isHermitian.eigenvalues i) •
        ((frozenResidualFiveRowGram_posSemidef e v hv)
          .isHermitian.eigenvectorBasis i) := by
  rw [frozenResidualFiveScaledAnalysisMap_comp_adjoint,
    LinearMap.smul_apply,
    frozenResidualFiveRowGram_eigenvector]
  rw [smul_smul]

/-- A determinant floor and trace ceiling for the literal row Gram give the
common covariance-eigenvalue floor needed for a five-dimensional small ball. -/
theorem frozenResidualFiveScaledEigen_lower
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    {delta T : ℝ}
    (hdet : delta ≤
      (frozenResidualFiveRowGram e v hv).det)
    (htrace :
      (frozenResidualFiveRowGram e v hv).trace ≤ T)
    (hT : 0 < T) (i : Fin 5) :
    (1 / 3 : ℝ) * (delta / T ^ 4) ≤
      (1 / 3 : ℝ) *
        (frozenResidualFiveRowGram_posSemidef e v hv)
          .isHermitian.eigenvalues i := by
  exact mul_le_mul_of_nonneg_left
    (Matrix.eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper
      (frozenResidualFiveRowGram e v hv)
      (frozenResidualFiveRowGram_posSemidef e v hv)
      hdet htrace hT i)
    (by norm_num)

/-- A literal five-test row-Gram determinant and trace certificate gives the
finite-test Gaussian small-ball bound, without a singular-value premise. -/
theorem measure_frozenResidualFiveTests_norm_le_of_det_trace
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    {delta T sigma u : ℝ}
    (hdet : delta ≤
      (frozenResidualFiveRowGram e v hv).det)
    (htrace :
      (frozenResidualFiveRowGram e v hv).trace ≤ T)
    (hT : 0 < T) (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ (1 / 3 : ℝ) * (delta / T ^ 4)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField e target v htarget hv
        trigonometricFiveTests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let K : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    frozenResidualFiveScaledAnalysisMap e v hv ∘ₗ
      (frozenResidualFiveScaledAnalysisMap e v hv).adjoint
  have hcovariance : ∀ a b : EuclideanSpace ℝ (Fin 5),
      cov[fun z ↦ inner ℝ a
          (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
            trigonometricFiveTests
            (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
        fun z ↦ inner ℝ b
          (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
            trigonometricFiveTests
            (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
        inner ℝ a (K b) := by
    intro a b
    have hcovariance := covariance_frozenHiddenTaylorConditionalResidualSectionFiniteTests_eq_gram
      hn e v hv trigonometricFiveTests a b
    dsimp only at hcovariance
    rw [← frozenResidualFiveScaledAnalysisMap_eq] at hcovariance
    exact hcovariance
  have hfield (z : InitializationCoordinate n r → ℝ) :
      frozenHiddenTaylorConditionalResidualSectionFiniteTestField e target v htarget hv
        trigonometricFiveTests (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
        frozenHiddenTaylorConditionalResidualSectionFiniteTestField e target v htarget hv
          trigonometricFiveTests 0 +
          RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
            trigonometricFiveTests
            (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
    exact frozenHiddenTaylorConditionalResidualSectionFiniteTestField_eq_offset_add hn e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target v htarget hv
      trigonometricFiveTests
  rw [show {z | ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField e target v htarget hv
      trigonometricFiveTests
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} =
      {z | ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField e target v htarget hv
        trigonometricFiveTests 0 +
        RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          trigonometricFiveTests
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} by
      ext z
      rw [hfield z]]
  exact measure_norm_const_add_le_of_hilbertGaussian_eigenfamily
    (frozenHiddenTaylorConditionalResidualSectionFiniteTestField e target v htarget hv
      trigonometricFiveTests 0)
    (hasGaussianLaw_frozenHiddenTaylorConditionalResidualSectionFiniteTests e v hv
      trigonometricFiveTests)
    K hcovariance
    (fun i ↦
      (frozenResidualFiveRowGram_posSemidef e v hv).isHermitian.eigenvectorBasis i)
    ((frozenResidualFiveRowGram_posSemidef e v hv)
      .isHermitian.eigenvectorBasis.orthonormal)
    (fun i ↦ (1 / 3 : ℝ) *
      (frozenResidualFiveRowGram_posSemidef e v hv).isHermitian.eigenvalues i)
    (by
      intro i
      dsimp [K]
      exact
        frozenResidualFiveScaledAnalysisMap_eigenvector e v hv i)
    hsigma
    (by
      intro i
      exact hsigma_lower.trans
        (frozenResidualFiveScaledEigen_lower e v hv hdet htrace hT i))

/-- The trigonometric five-test Gram certificate controls the full literal
frozen residual section through orthonormal-test contraction. -/
theorem measure_frozenResidual_norm_le_of_det_trace
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    {delta T sigma u : ℝ}
    (hdet : delta ≤
      (frozenResidualFiveRowGram e v hv).det)
    (htrace :
      (frozenResidualFiveRowGram e v hv).trace ≤ T)
    (hT : 0 < T) (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ (1 / 3 : ℝ) * (delta / T ^ 4)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target v htarget hv‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
            target v htarget hv‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField e target v htarget hv
          trigonometricFiveTests
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} := by
        apply measure_mono
        intro z hz
        exact
          (RealTrigPolynomial
            .norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal
            trigonometricFiveTests orthonormal_trigonometricFiveTests _).trans hz
    _ ≤ _ :=
      measure_frozenResidualFiveTests_norm_le_of_det_trace
        hn e target v htarget hv hdet htrace hT hsigma hsigma_lower

/-- The exact standardized-amplitude push-forward law inherits the
trigonometric five-test row-Gram small-ball estimate. -/
theorem measure_map_frozenResidual_norm_le_of_det_trace
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    {delta T sigma u : ℝ}
    (hdet : delta ≤
      (frozenResidualFiveRowGram e v hv).det)
    (htrace :
      (frozenResidualFiveRowGram e v hv).trace ≤ T)
    (hT : 0 < T) (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ (1 / 3 : ℝ) * (delta / T ^ 4)) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  have hamp : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical)
  rw [Measure.map_apply hamp
    (measurableSet_frozenHiddenTaylorConditionalResidualSectionL2_norm_le
      hn e target v htarget hv u)]
  exact measure_frozenResidual_norm_le_of_det_trace
    hn e target v htarget hv hdet htrace hT hsigma hsigma_lower

/-- The row-Gram certificate supplies the exact two-charge conditional
coefficient-energy tail used by compactified chord transport. -/
theorem measure_map_frozenResidual_energy_le_of_det_trace
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (G : Set (InitialAmplitudeEuclideanSpace n)) (kappa u : ℝ)
    (hkappa : 0 < kappa) (hu : 0 ≤ u)
    (hlower : ∀ xi ∈ G,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
        inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
    {delta T sigma : ℝ}
    (hdet : delta ≤
      (frozenResidualFiveRowGram e v hv).det)
    (htrace :
      (frozenResidualFiveRowGram e v hv).trace ≤ T)
    (hT : 0 < T) (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ (1 / 3 : ℝ) * (delta / T ^ 4)) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ kappa * u ^ 2} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) Gᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  have hsublevel : {xi | kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
      target v htarget hv‖ ^ 2 ≤ kappa * u ^ 2} ⊆
      {xi | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
        target v htarget hv‖ ≤ u} := by
    intro xi hxi
    apply (sq_le_sq₀ (norm_nonneg _) hu).mp
    exact (mul_le_mul_left hkappa).mp hxi
  calc
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
          (physicalInitialAmplitudeOfEuclidean xi) target v ≤ kappa * u ^ 2} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r)) Gᶜ +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi | kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
            target v htarget hv‖ ^ 2 ≤ kappa * u ^ 2} :=
      measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_residual_norm_sq_lower_on
        hn e target v htarget hv _ G kappa hlower
    _ ≤ ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r)) Gᶜ +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
            target v htarget hv‖ ≤ u} :=
      add_le_add_left (measure_mono hsublevel) _
    _ ≤ _ := add_le_add_left
      (measure_map_frozenResidual_norm_le_of_det_trace
        hn e target v htarget hv hdet htrace hT hsigma hsigma_lower) _

/-- Under a unit section envelope, the determinant certificate alone supplies
the trace input for the exact two-charge coefficient-energy tail. -/
theorem measure_map_frozenResidual_energy_le_of_det_unit_section
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1)
    (G : Set (InitialAmplitudeEuclideanSpace n)) (kappa u : ℝ)
    (hkappa : 0 < kappa) (hu : 0 ≤ u)
    (hlower : ∀ xi ∈ G,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
        inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
    {delta sigma : ℝ}
    (hdet : delta ≤ (frozenResidualFiveRowGram e v hv).det)
    (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ (1 / 3 : ℝ) * (delta / (5 : ℝ) ^ 4)) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ kappa * u ^ 2} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) Gᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact measure_map_frozenResidual_energy_le_of_det_trace
    hn e target v htarget hv G kappa u hkappa hu hlower hdet
    (trace_frozenResidualFiveRowGram_le_five hn e v hv hsection)
    (by norm_num) hsigma hsigma_lower

end

end MMNNTrain
