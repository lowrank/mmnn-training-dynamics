import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeProjectedGaussian
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScore
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreAmplitudePolynomialIntegrability
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceStandardization
import MMNNTrain.Initialization.ProbabilityBounds.InitializationSignedQuadraticMatrixGaussianTail
import MMNNTrain.Initialization.ProbabilityBounds.InitializationHermitianQuadraticGaussianSmallBall
import Mathlib.Tactic

set_option maxHeartbeats 1000000

/-!
# Frozen-environment Gaussian polynomial form of the exact score

For a fixed non-amplitude environment, target section, source section, and
hidden-space test vector, the literal first-kick score is a Gaussian linear
form plus a centered Hermitian quadratic form in the standardized amplitudes.
This is the algebraic interface needed to apply the signed full-matrix
small-ball estimate to the actual score; its spectral and linear-margin
bounds remain separate hypotheses.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The quadratic coefficient matrix after projecting the exact score onto a
fixed hidden-space vector. -/
private def exactScoreProjectedQuadraticHiddenMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (i : Fin r) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun k l ↦ initialHiddenKickScoreQuadraticCoefficient e v i k l

def exactScoreProjectedQuadraticCoefficientMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (w : Fin r → ℝ) :
  Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, w i • exactScoreProjectedQuadraticHiddenMatrix e v i

/-- Entrywise form of the projected quadratic coefficient matrix. Exposing
this formula lets paper-facing estimates use the original integral
coefficients without unfolding the private matrix family. -/
theorem exactScoreProjectedQuadraticCoefficientMatrix_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (w : Fin r → ℝ)
    (k l : Fin n) :
    exactScoreProjectedQuadraticCoefficientMatrix e v w k l =
      ∑ i, w i * initialHiddenKickScoreQuadraticCoefficient e v i k l := by
  simp [exactScoreProjectedQuadraticCoefficientMatrix,
    exactScoreProjectedQuadraticHiddenMatrix, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]

/-- The Hermitian matrix of the projected quadratic score in standardized
amplitude coordinates. -/
def exactScoreProjectedHermitianMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (w : Fin r → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ ^ 2 •
    sourceInitialHiddenQuadraticSymmetricPart
      (exactScoreProjectedQuadraticCoefficientMatrix e v w)

/-- The coefficient vector of the projected linear score in the isotropic
standardized amplitude coordinates. -/
def exactScoreProjectedLinearCovector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ) (w : Fin r → ℝ) :
    InitialAmplitudeEuclideanSpace n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun l ↦ (Real.sqrt (n : ℝ))⁻¹ *
      ∑ i, w i * initialHiddenKickScoreLinearCoefficient e target v i l)

/-- The Gaussian part includes the deterministic trace shift of the quadratic
term, so the remaining quadratic polynomial is centered. -/
def exactScoreProjectedGaussianPart {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ) (w : Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) : ℝ :=
  (1 / 3 : ℝ) *
      (exactScoreProjectedHermitianMatrix e v w).trace +
    inner ℝ (exactScoreProjectedLinearCovector e target v w)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)

/-- The exact score projected onto a fixed hidden-space vector, with the
amplitude block still random and the other environment frozen. -/
def exactScoreProjectedAtInitialization {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ) (w : Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) : ℝ :=
  ∑ i, w i * initialHiddenKickScore e target
    (initializationOutputAmplitudeVector n r z) v i

private theorem initializationOutputAmplitude_eq_invSqrt_standardized
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (l : Fin n) :
    initializationOutputAmplitudeVector n r z l =
      (Real.sqrt (n : ℝ))⁻¹ *
        (EuclideanSpace.equiv (Fin n) ℝ
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) l := by
  have hcoord :
      (EuclideanSpace.equiv (Fin n) ℝ
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) l =
        Real.sqrt (n : ℝ) * initializationOutputAmplitudeVector n r z l := by
    rw [initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul,
      (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply]
    rfl
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnReal)
  rw [hcoord]
  field_simp

private theorem sourceInitialHiddenQuadraticMatrixForm_eq_coordinate_sum
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm Q xi =
      ∑ k, ∑ l, xi.ofLp k * Q k l * xi.ofLp l := by
  unfold sourceInitialHiddenQuadraticMatrixForm
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [star_trivial, dotProduct, Matrix.mulVec]
  change (∑ k, (∑ l, Q k l * xi.ofLp l) * xi.ofLp k) =
    ∑ k, ∑ l, xi.ofLp k * Q k l * xi.ofLp l
  apply Finset.sum_congr rfl
  intro k _
  calc
    (∑ l, Q k l * xi.ofLp l) * xi.ofLp k =
        xi.ofLp k * ∑ l, Q k l * xi.ofLp l := by ring
    _ = ∑ l, xi.ofLp k * (Q k l * xi.ofLp l) := by rw [Finset.mul_sum]
    _ = ∑ l, xi.ofLp k * Q k l * xi.ofLp l := by
      apply Finset.sum_congr rfl
      intro l _
      ring

theorem exactScoreProjectedHermitianMatrix_isHermitian
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (w : Fin r → ℝ) :
    (exactScoreProjectedHermitianMatrix e v w).IsHermitian := by
  unfold exactScoreProjectedHermitianMatrix
  exact Matrix.IsHermitian.smul
    (sourceInitialHiddenQuadraticSymmetricPart_isHermitian _)
    (isSelfAdjoint_iff.mpr rfl)

/-- The exact fixed-environment score projection is a Gaussian linear part plus
the centered signed Hermitian quadratic form of its literal symmetrized matrix.
No independence between the two parts is required. -/
theorem exactScoreProjectedAtInitialization_eq_gaussianPart_add_centeredQuadratic
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (w : Fin r → ℝ) (z : InitializationCoordinate n r → ℝ)
    (htarget : Continuous target) (hv : Continuous v) :
    exactScoreProjectedAtInitialization e target v w z =
      exactScoreProjectedGaussianPart e target v w z +
        sourceInitialHiddenQuadraticHermitianCenteredForm
          (exactScoreProjectedHermitianMatrix e v w)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let C := exactScoreProjectedQuadraticCoefficientMatrix e v w
  let Q := exactScoreProjectedHermitianMatrix e v w
  have ha (l : Fin n) : initializationOutputAmplitudeVector n r z l =
      (Real.sqrt (n : ℝ))⁻¹ * xi.ofLp l := by
    simpa only [xi, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply] using
      initializationOutputAmplitude_eq_invSqrt_standardized hn z l
  have hscore (i : Fin r) : initialHiddenKickScore e target
      (initializationOutputAmplitudeVector n r z) v i =
        (∑ l, initializationOutputAmplitudeVector n r z l *
          initialHiddenKickScoreLinearCoefficient e target v i l) +
          ∑ k, ∑ l, initializationOutputAmplitudeVector n r z k *
            initializationOutputAmplitudeVector n r z l *
              initialHiddenKickScoreQuadraticCoefficient e v i k l :=
    initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous
      e target (initializationOutputAmplitudeVector n r z) v i htarget hv
  have hquad :
      (∑ i, w i * ∑ k, ∑ l,
        initializationOutputAmplitudeVector n r z k * initializationOutputAmplitudeVector n r z l *
          initialHiddenKickScoreQuadraticCoefficient e v i k l) =
        sourceInitialHiddenQuadraticMatrixForm Q xi := by
    have hquadEach (i : Fin r) :
      (∑ k, ∑ l, initializationOutputAmplitudeVector n r z k *
          initializationOutputAmplitudeVector n r z l *
            initialHiddenKickScoreQuadraticCoefficient e v i k l) =
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
            sourceInitialHiddenQuadraticMatrixForm
              (exactScoreProjectedQuadraticHiddenMatrix e v i) xi := by
      rw [sourceInitialHiddenQuadraticMatrixForm_eq_coordinate_sum]
      change (∑ k, ∑ l, initializationOutputAmplitudeVector n r z k *
          initializationOutputAmplitudeVector n r z l *
            initialHiddenKickScoreQuadraticCoefficient e v i k l) =
        (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
          ∑ k, ∑ l, xi.ofLp k *
            initialHiddenKickScoreQuadraticCoefficient e v i k l * xi.ofLp l
      simp_rw [ha, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    change (∑ i, w i * ∑ k, ∑ l,
      initializationOutputAmplitudeVector n r z k * initializationOutputAmplitudeVector n r z l *
        initialHiddenKickScoreQuadraticCoefficient e v i k l) =
      sourceInitialHiddenQuadraticMatrixForm
        ((Real.sqrt (n : ℝ))⁻¹ ^ 2 •
          sourceInitialHiddenQuadraticSymmetricPart C) xi
    rw [sourceInitialHiddenQuadraticMatrixForm_smul,
      sourceInitialHiddenQuadraticMatrixForm_symmetricPart]
    calc
      (∑ i, w i * ∑ k, ∑ l,
          initializationOutputAmplitudeVector n r z k * initializationOutputAmplitudeVector n r z l *
            initialHiddenKickScoreQuadraticCoefficient e v i k l) =
          ∑ i, (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
            (w i * sourceInitialHiddenQuadraticMatrixForm
              (exactScoreProjectedQuadraticHiddenMatrix e v i) xi) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hquadEach]
          ring
      _ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
            ∑ i, w i * sourceInitialHiddenQuadraticMatrixForm
              (exactScoreProjectedQuadraticHiddenMatrix e v i) xi := by
          calc
            _ = ∑ i, (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
                (w i * sourceInitialHiddenQuadraticMatrixForm
                  (exactScoreProjectedQuadraticHiddenMatrix e v i) xi) := rfl
          _ = _ := by rw [Finset.mul_sum]
      _ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
            sourceInitialHiddenQuadraticMatrixForm C xi := by
          congr 1
          rw [show C = ∑ i, w i • exactScoreProjectedQuadraticHiddenMatrix e v i by rfl,
            sourceInitialHiddenQuadraticMatrixForm_sum]
          simp only [sourceInitialHiddenQuadraticMatrixForm_smul]
  have hlinear :
      (∑ i, w i * ∑ l, initializationOutputAmplitudeVector n r z l *
        initialHiddenKickScoreLinearCoefficient e target v i l) =
      inner ℝ (exactScoreProjectedLinearCovector e target v w) xi := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    simp only [exactScoreProjectedLinearCovector, EuclideanSpace.equiv,
      PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [ha]
    apply Finset.sum_congr rfl
    intro l _
    calc
      ∑ i, w i * ((Real.sqrt (n : ℝ))⁻¹ * xi.ofLp l *
          initialHiddenKickScoreLinearCoefficient e target v i l) =
        (∑ i, (Real.sqrt (n : ℝ))⁻¹ *
          (w i * initialHiddenKickScoreLinearCoefficient e target v i l)) * xi.ofLp l := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = _ := rfl
  calc
    exactScoreProjectedAtInitialization e target v w z =
        (∑ i, w i * ∑ l, initializationOutputAmplitudeVector n r z l *
          initialHiddenKickScoreLinearCoefficient e target v i l) +
        ∑ i, w i * ∑ k, ∑ l,
          initializationOutputAmplitudeVector n r z k * initializationOutputAmplitudeVector n r z l *
            initialHiddenKickScoreQuadraticCoefficient e v i k l := by
      simp only [exactScoreProjectedAtInitialization]
      simp_rw [hscore, mul_add]
      rw [Finset.sum_add_distrib]
    _ = inner ℝ (exactScoreProjectedLinearCovector e target v w) xi +
        sourceInitialHiddenQuadraticMatrixForm Q xi := by rw [hlinear, hquad]
    _ = exactScoreProjectedGaussianPart e target v w z +
        sourceInitialHiddenQuadraticHermitianCenteredForm Q xi := by
      simp only [exactScoreProjectedGaussianPart,
        sourceInitialHiddenQuadraticHermitianCenteredForm, Q]
      ring

/-- The Gaussian component of the exact score decomposition has variance
exactly one third of the squared coefficient-vector norm. -/
theorem variance_exactScoreProjectedGaussianPart
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (w : Fin r → ℝ) :
    Var[exactScoreProjectedGaussianPart e target v w;
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))] =
        (1 / 3 : ℝ) * ‖exactScoreProjectedLinearCovector e target v w‖ ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let c := exactScoreProjectedLinearCovector e target v w
  let lin : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦ inner ℝ c (xi z)
  let shift := (1 / 3 : ℝ) * (exactScoreProjectedHermitianMatrix e v w).trace
  have hlin : HasGaussianLaw lin μ := by
    simpa only [lin, xi, innerSL_apply_apply] using
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun
        (innerSL ℝ c)
  have hlinLaw : HasLaw lin (gaussianReal μ[lin] Var[lin; μ].toNNReal) μ :=
    ⟨hlin.aemeasurable, hlin.map_eq_gaussianReal⟩
  have hshiftLaw : HasLaw (fun z ↦ shift + lin z)
      (gaussianReal (μ[lin] + shift) Var[lin; μ].toNNReal) μ :=
    gaussianReal_const_add hlinLaw shift
  have hgLaw : HasLaw (exactScoreProjectedGaussianPart e target v w)
      (gaussianReal (μ[lin] + shift) Var[lin; μ].toNNReal) μ := hshiftLaw
  have hcov := covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp
    (r := r) hn (1 : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n) c c
  have hlinVar : Var[lin; μ] = (1 / 3 : ℝ) * ‖c‖ ^ 2 := by
    rw [← covariance_self hlin.aemeasurable]
    simpa [lin, xi, μ, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using hcov
  rw [hgLaw.variance_eq, variance_id_gaussianReal, hlinVar]
  rw [Real.coe_toNNReal _ (by positivity : 0 ≤ (1 / 3 : ℝ) * ‖c‖ ^ 2)]

#print axioms exactScoreProjectedQuadraticCoefficientMatrix_apply

end

end MMNNTrain
