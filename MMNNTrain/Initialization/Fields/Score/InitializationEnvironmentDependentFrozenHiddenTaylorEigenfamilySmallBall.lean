import MMNNTrain.Scaffold.Probability.SmallBall.GaussianHilbertCovarianceFiveSmallBallEigenfamily
import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorConditionalLaw
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorEnergyUpper
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidualSectionBound

/-!
The general covariance-eigenfamily small-ball route for an
environment-selected frozen hidden-Taylor candidate.

The exposed fiber can have genuinely nonzero off-diagonal covariances.  This
file therefore packages an orthonormal covariance eigenfamily, rather than
requiring coordinatewise covariance factors.  It reuses the existing Hilbert
Gaussian small-ball theorem and conditional-kernel integration; the remaining
analytic task is to establish the certificate for the compactified chord
sections on a high-probability chart-good event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A coordinate entry of a real finite matrix is the corresponding inner
product between Euclidean coordinate vectors after applying its canonical
Euclidean linear realization. -/
private theorem basisFun_inner_matrix_toEuclideanLin_basisFun
    (C : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    inner ℝ (EuclideanSpace.basisFun (Fin 5) ℝ i)
      (C.toEuclideanLin (EuclideanSpace.basisFun (Fin 5) ℝ j)) = C i j := by
  rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.ofLp_toLpLin,
    PiLp.ofLp_single, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one]
  rfl

/-- The bilinear form of a real finite matrix in Euclidean coordinates is the
usual double coordinate sum. -/
private theorem inner_matrix_toEuclideanLin_eq_sum
    (C : Matrix (Fin 5) (Fin 5) ℝ)
    (x y : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ x (C.toEuclideanLin y) =
      ∑ i, ∑ j, x i * y j * C i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [star_trivial, dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For a Gaussian Euclidean five-vector, its coordinate covariance matrix
represents the covariance of all Euclidean linear functionals.  This is the
finite-dimensional bookkeeping bridge from entrywise covariance formulas to
the operator form consumed by the eigenfamily small-ball theorem. -/
private theorem covariance_inner_euclidean_eq_matrix_toEuclideanLin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : Ω → EuclideanSpace ℝ (Fin 5)) (hGaussian : HasGaussianLaw Y P)
    (C : Matrix (Fin 5) (Fin 5) ℝ)
    (hcoordinates : ∀ i j,
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P] = C i j)
    (a b : EuclideanSpace ℝ (Fin 5)) :
    cov[fun ω ↦ inner ℝ a (Y ω), fun ω ↦ inner ℝ b (Y ω); P] =
      inner ℝ a (C.toEuclideanLin b) := by
  let X : Fin 5 → Ω → ℝ := fun i ω ↦ Y ω i
  have hX : ∀ i, MemLp (X i) 2 P := by
    intro i
    simpa only [X, EuclideanSpace.coe_proj] using
      (hGaussian.map_fun (EuclideanSpace.proj i)).memLp_two
  let _ : IsProbabilityMeasure P := hGaussian.isProbabilityMeasure
  have hmem : MemLp id 2 (P.map Y) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hGaussian.aemeasurable).2
      hGaussian.memLp_two
  have hleft : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 5) ↦
      inner ℝ a x) (P.map Y) :=
    (continuous_inner.measurable2 measurable_const measurable_id).aestronglyMeasurable
  have hright : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 5) ↦
      inner ℝ b x) (P.map Y) :=
    (continuous_inner.measurable2 measurable_const measurable_id).aestronglyMeasurable
  have hmap : (fun ω ↦ (EuclideanSpace.equiv (Fin 5) ℝ).symm (X · ω)) = Y := by
    funext ω
    change (EuclideanSpace.equiv (Fin 5) ℝ).symm
      ((EuclideanSpace.equiv (Fin 5) ℝ) (Y ω)) = Y ω
    exact (EuclideanSpace.equiv (Fin 5) ℝ).symm_apply_apply _
  calc
    cov[fun ω ↦ inner ℝ a (Y ω), fun ω ↦ inner ℝ b (Y ω); P] =
        cov[(fun x ↦ inner ℝ a x), (fun x ↦ inner ℝ b x); P.map Y] :=
      (covariance_map hleft hright hGaussian.aemeasurable).symm
    _ = covarianceBilin (P.map Y) a b :=
      (covarianceBilin_apply_eq_cov hmem a b).symm
    _ = ∑ i, ∑ j, a i * b j * cov[X i, X j; P] := by
      rw [← hmap]
      exact covarianceBilin_apply_pi hX a b
    _ = ∑ i, ∑ j, a i * b j * C i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hcoordinates i j]
    _ = inner ℝ a (C.toEuclideanLin b) :=
      (inner_matrix_toEuclideanLin_eq_sum C a b).symm

/-- A real finite covariance representation is automatically positive
semidefinite.  This packages the symmetry and nonnegativity already carried
by covariance, so later determinant certificates need not assume positivity
again. -/
private theorem posSemidef_matrix_of_gaussian_covariance_representation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : Ω → EuclideanSpace ℝ (Fin 5)) (hGaussian : HasGaussianLaw Y P)
    (C : Matrix (Fin 5) (Fin 5) ℝ)
    (hcovariance : ∀ a b : EuclideanSpace ℝ (Fin 5),
      cov[fun ω ↦ inner ℝ a (Y ω), fun ω ↦ inner ℝ b (Y ω); P] =
        inner ℝ a (C.toEuclideanLin b)) :
    C.PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  refine ⟨?_, ?_⟩
  · intro a b
    calc
      inner ℝ (C.toEuclideanLin a) b = inner ℝ b (C.toEuclideanLin a) :=
        real_inner_comm _ _
      _ = cov[fun ω ↦ inner ℝ b (Y ω), fun ω ↦ inner ℝ a (Y ω); P] :=
        (hcovariance b a).symm
      _ = cov[fun ω ↦ inner ℝ a (Y ω), fun ω ↦ inner ℝ b (Y ω); P] :=
        covariance_comm _ _
      _ = inner ℝ a (C.toEuclideanLin b) := hcovariance a b
  · intro a
    change 0 ≤ inner ℝ (C.toEuclideanLin a) a
    have hinner : AEMeasurable (fun ω ↦ inner ℝ a (Y ω)) P :=
      (continuous_inner.measurable2 measurable_const measurable_id).aemeasurable.comp_aemeasurable
        hGaussian.aemeasurable
    rw [real_inner_comm, ← hcovariance a a, covariance_self hinner]
    exact variance_nonneg _ _

/-- A fixed covector's normal component is measurable in the exposed
environment.  The measurable finite Gram selector avoids any measurability
claim about a subspace-valued map. -/
private theorem measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjection_apply
    (n r M : ℕ) (u : Fin r → ℝ) :
    Measurable (fun e : OuterWeightMatrixEnvironment n r ↦
      outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm u)) := by
  let N := outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M
  let f : OuterWeightMatrixEnvironment n r → Fin r → ℝ := fun e ↦ (N e).mulVec u
  have hN : Measurable N :=
    measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M
  have hf : Measurable f := by
    refine measurable_pi_lambda _ fun i ↦ ?_
    change Measurable (fun e ↦ ∑ j, N e i j * u j)
    apply Finset.measurable_sum
    intro j _
    exact (hN.eval_matrix (i := i) (j := j)).mul measurable_const
  have heq : (fun e : OuterWeightMatrixEnvironment n r ↦
      outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm u)) =
      fun e ↦ (EuclideanSpace.equiv (Fin r) ℝ).symm (f e) := by
    funext e
    change outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm u) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm ((N e).mulVec u)
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    change (EuclideanSpace.equiv (Fin r) ℝ)
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm u)) =
      (N e).mulVec u
    symm
    dsimp only [N]
    rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix,
      outerWeightNormalProjectionMatrix_mulVec]
  rw [heq]
  exact (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp hf

/-- The environment-selected frozen candidate represented in the Euclidean
five-dimensional codomain used by the Hilbert Gaussian small-ball theorem. -/
noncomputable def initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ) (z : InitializationCoordinate n r → ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm
    (initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
      n r M 5 target v u z)

/-- Coordinates of the Euclidean candidate are the original score
coordinates. -/
theorem initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean_apply
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ) (z : InitializationCoordinate n r → ℝ) (i : Fin 5) :
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean n r M target v u z i =
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v u z i := by
  rfl

/-- The concrete covariance matrix of the full selected five-score fiber.
Its entries are written using the exposed coefficient rows and projected
covectors, so a later determinant argument has no hidden probabilistic
normalization. -/
def initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦
    (outerWeightVariance r : ℝ) *
      (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
        ep.2 target v i k *
        outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v j k) *
      inner ℝ
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j)))

/-- The entries of the concrete covariance matrix are exactly the coordinate
covariances of the translated full score fiber. -/
theorem initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_apply
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (i j : Fin 5) :
    cov[(fun x : Fin 5 → ℝ ↦ x i), (fun x : Fin 5 → ℝ ↦ x j);
      (((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M 5 target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M 5 v htarget hvmeas u)).snd) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
            n r M 5 target v u)
          (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
            n r M 5 v htarget hvmeas u)).snd) ep] =
      initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep i j := by
  exact initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_covariance
    n r M 5 v htarget hvmeas u ep i j

/-- The displayed covariance matrix is measurable in the exposed environment
and tangential response.  Its normal factor uses the measurable Gram-selector
matrix rather than a measurable field of subspaces. -/
theorem measurable_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) :
    Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep) := by
  have hcoefficient (i : Fin 5) (k : Fin n) :
      Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
        outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1 ep.2
          target v i k) :=
    measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
      n r M 5 v htarget hvmeas i k
  have hnormal (i : Fin 5) :
      Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
        outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))) :=
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjection_apply n r M (u i)).comp
      measurable_fst
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  unfold initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
  change Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
    (outerWeightVariance r : ℝ) *
        (∑ k : Fin n,
          outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1 ep.2
              target v i k *
            outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1 ep.2
              target v j k) *
      inner ℝ
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))))
  refine (measurable_const.mul ?_).mul ?_
  · apply Finset.measurable_sum
    intro k _
    exact (hcoefficient i k).mul (hcoefficient j k)
  · exact continuous_inner.measurable2 (hnormal i) (hnormal j)

/-- The determinant of the displayed covariance matrix is measurable. -/
theorem measurable_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_det
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) :
    Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).det) := by
  let G := initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v u
  have hG : Measurable G :=
    measurable_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M v htarget hvmeas u
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦ hG.eval_matrix (i := sigma i) (j := i)

/-- The trace of the displayed covariance matrix is measurable. -/
theorem measurable_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_trace
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) :
    Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).trace) := by
  let G := initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v u
  have hG : Measurable G :=
    measurable_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M v htarget hvmeas u
  change Measurable (fun ep ↦ ∑ i, G ep i i)
  apply Finset.measurable_sum
  intro i _
  exact hG.eval_matrix (i := i) (j := i)

/-- The covariance trace is exactly the sum of the five displayed normal
response variances. -/
theorem initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_trace_eq
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).trace =
      ∑ i, (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2 := by
  unfold Matrix.trace Matrix.diag
    initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
  apply Finset.sum_congr rfl
  intro i _
  have hsum :
      (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
        ep.2 target v i k *
        outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k) =
        ∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, real_inner_self_eq_norm_sq]

/-- Five uniform diagonal-variance bounds give a trace ceiling for the
concrete covariance matrix. -/
theorem initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_trace_le_of_diagonal
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) {T : ℝ}
    (hdiagonal : ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2 ≤ T / 5) :
    (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).trace ≤ T := by
  rw [initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_trace_eq]
  calc
    (∑ i, (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2) ≤
        ∑ _ : Fin 5, T / 5 := by
      apply Finset.sum_le_sum
      intro i _
      exact hdiagonal i
    _ = T := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring

/-- Orthogonal projection onto the normal complement never increases the
Euclidean norm.  Keeping this as a named lemma removes the moving subspace
from upper-tail estimates. -/
theorem norm_outerWeightNormalProjection_le (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (x : OuterWeightRowEuclideanSpace r) :
    ‖outerWeightNormalProjection r V x‖ ≤ ‖x‖ := by
  simp only [outerWeightNormalProjection]
  exact (Vᗮ).norm_starProjection_apply_le x

/-- Every selected coordinate covector has unit Euclidean energy. -/
theorem norm_sq_initializationCoordinateCovectorFamily
    {r q : ℕ} (a : Fin q → Fin r) (i : Fin q) :
    ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      (initializationCoordinateCovectorFamily a i)‖ ^ 2 = 1 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [initializationCoordinateCovectorFamily, Finset.sum_ite_eq']

/-- A deterministic bound on the five coefficient energies and the selected
covectors gives a trace ceiling.  In particular, the moving normal subspace
does not need a separate upper-tail estimate. -/
theorem
    initializationEnvironmentDependentFrozenCandidateCovariance_trace_le_of_energy
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) {T : ℝ}
    (hdiagonal : ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) *
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (u i)‖ ^ 2 ≤ T / 5) :
    (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).trace ≤ T := by
  apply initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_trace_le_of_diagonal
  intro i
  let E : ℝ := ∑ k,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
      ep.2 target v i k ^ 2
  have hE : 0 ≤ E := by
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hfactor : 0 ≤ (outerWeightVariance r : ℝ) * E := by
    exact mul_nonneg NNReal.zero_le_coe hE
  calc
    (outerWeightVariance r : ℝ) * E *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2 ≤
        (outerWeightVariance r : ℝ) * E *
          ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (u i)‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (norm_outerWeightNormalProjection_le r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))) hfactor
    _ ≤ T / 5 := by
      exact hdiagonal i

/-- The canonical chart event for a determinant floor and trace ceiling of
the literal dynamic covariance matrix. -/
def initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ) (d T : ℝ) :
    Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  {ep | d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).det ∧
    (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).trace ≤ T}

/-- The literal determinant/trace chart event is measurable. -/
theorem measurableSet_initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) (d T : ℝ) :
    MeasurableSet (initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
      n r M target v u d T) := by
  unfold initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const
      (measurable_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_det
        n r M v htarget hvmeas u)
  · exact measurableSet_le
      (measurable_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_trace
        n r M v htarget hvmeas u) measurable_const

/-- The economical analytic chart event: a determinant floor together with
five unprojected coefficient-energy ceilings.  Projection contraction turns
its second component into the covariance trace ceiling. -/
def initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ) (d T : ℝ) :
    Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  {ep | d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).det ∧
    ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) *
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (u i)‖ ^ 2 ≤ T / 5}

/-- The determinant and unprojected diagonal-energy chart event is Borel. -/
theorem
    measurableSet_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) (d T : ℝ) :
    MeasurableSet
      (initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
        n r M target v u d T) := by
  unfold initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const
      (measurable_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_det
        n r M v htarget hvmeas u)
  · change MeasurableSet
      ({ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) |
        ∀ i : Fin 5,
          (outerWeightVariance r : ℝ) *
              (∑ k,
                outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
                  n r M 5 ep.1 ep.2 target v i k ^ 2) *
            ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (u i)‖ ^ 2 ≤ T / 5} : Set _)
    rw [← Set.iInter_ofPred]
    apply MeasurableSet.iInter
    intro i
    have henergy : Measurable (fun ep :
        OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
        ∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) := by
      apply Finset.measurable_sum
      intro k _
      exact (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
        n r M 5 v htarget hvmeas i k).pow_const 2
    exact measurableSet_le ((measurable_const.mul henergy).mul measurable_const)
      measurable_const

/-- For literal selected output coordinates, the energy event has no covector
factor: each coordinate covector has squared norm one. -/
theorem mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_coordinate_energy
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (a : Fin 5 → Fin r)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) {d T : ℝ}
    (hdet : d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v (initializationCoordinateCovectorFamily a) ep).det)
    (henergy : ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) ≤ T / 5) :
    ep ∈ initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
      n r M target v (initializationCoordinateCovectorFamily a) d T := by
  refine ⟨hdet, ?_⟩
  intro i
  rw [norm_sq_initializationCoordinateCovectorFamily]
  simpa using henergy i

/-- A standardized-amplitude cap and five residual-section energy ceilings
place the literal selected-coordinate covariance in the determinant-energy
chart.  The remaining determinant premise is intentionally separate. -/
theorem mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_amplitude_cap
    {n : ℕ} (hn : n ≠ 0) (r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hv : ∀ e j, Continuous (v e j))
    (a : Fin 5 → Fin r)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) {d T B : ℝ}
    (hdet : d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v (initializationCoordinateCovectorFamily a) ep).det)
    (hB : 0 ≤ B)
    (hxi : ∀ k, |Real.sqrt (n : ℝ) *
      outerWeightMatrixEnvironmentOutputAmplitude n r ep.1 k| ≤ B)
    (hsection : ∀ i,
      (outerWeightVariance r : ℝ) * B ^ 2 *
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M ep.1 ep.2
          target (v ep.1 i) htarget (hv ep.1 i)‖ ^ 2 ≤ T / 5) :
    ep ∈ initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
      n r M target v (initializationCoordinateCovectorFamily a) d T := by
  apply mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_coordinate_energy
    n r M target v a ep hdet
  intro i
  calc
    (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) ≤
        (outerWeightVariance r : ℝ) *
          (B ^ 2 *
            ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M ep.1 ep.2
              target (v ep.1 i) htarget (hv ep.1 i)‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left
        (sum_sq_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient_le
          hn r M v htarget hv ep i hB hxi)
      exact NNReal.zero_le_coe
    _ ≤ T / 5 := by
      simpa only [mul_assoc] using hsection i

/-- Uniform physical amplitude, bias, target, and section envelopes discharge
the five residual-section ceilings.  Thus only the determinant lower bound is
analytic once these ordinary coordinate bounds are charged. -/
theorem mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_envelopes
    {n : ℕ} (hn : n ≠ 0) (r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htargetCont : Continuous target) (hvCont : ∀ e j, Continuous (v e j))
    (a : Fin 5 → Fin r)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {d T B biasCap targetCap amplitudeCap sectionCap : ℝ}
    (hdet : d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v (initializationCoordinateCovectorFamily a) ep).det)
    (hB : 0 ≤ B) (hbiasCap : 0 ≤ biasCap) (htargetCap : 0 ≤ targetCap)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hsectionCap : 0 ≤ sectionCap)
    (hstandardizedCap : Real.sqrt (n : ℝ) * amplitudeCap ≤ B)
    (hbias : |outerWeightMatrixEnvironmentOutputBias n r ep.1| ≤ biasCap)
    (htarget : ∀ x, |target x| ≤ targetCap)
    (hamplitude : ∀ k, |outerWeightMatrixEnvironmentOutputAmplitude n r ep.1 k| ≤ amplitudeCap)
    (hsection : ∀ i, ∀ x ∈ Icc (-1 : ℝ) 1, |v ep.1 i x| ≤ sectionCap)
    (htrace : (outerWeightVariance r : ℝ) * B ^ 2 *
      ((biasCap + targetCap + (n : ℝ) * amplitudeCap) * sectionCap) ^ 2 ≤ T / 5) :
    ep ∈ initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
      n r M target v (initializationCoordinateCovectorFamily a) d T := by
  apply mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_amplitude_cap
    hn r M v htargetCont hvCont a ep hdet hB
  · intro k
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hamplitude k) (Real.sqrt_nonneg _)).trans
      hstandardizedCap
  · intro i
    let C := (biasCap + targetCap + (n : ℝ) * amplitudeCap) * sectionCap
    have hC : 0 ≤ C := by
      dsimp only [C]
      positivity
    have hnorm : ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M ep.1
        ep.2 target (v ep.1 i) htargetCont (hvCont ep.1 i)‖ ≤ C := by
      exact norm_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_le_of_bounds
        n r M ep.1 ep.2 target (v ep.1 i) htargetCont (hvCont ep.1 i)
        hbiasCap htargetCap hamplitudeCap hsectionCap hbias htarget hamplitude (hsection i)
    calc
      (outerWeightVariance r : ℝ) * B ^ 2 *
          ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M ep.1 ep.2
            target (v ep.1 i) htargetCont (hvCont ep.1 i)‖ ^ 2 ≤
          (outerWeightVariance r : ℝ) * B ^ 2 * C ^ 2 := by
        gcongr
      _ ≤ T / 5 := by
        simpa only [C] using htrace

/-- The only random upper-envelope conditions needed after the deterministic
residual bound: a covariance determinant floor, an output-bias cap, and a
physical output-amplitude cap. -/
def initializationEnvironmentDependentFrozenCandidateRawDetOutputCapEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d biasCap amplitudeCap : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v
      (initializationCoordinateCovectorFamily a)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)).det ∧
    |outerWeightMatrixEnvironmentOutputBias n r (outerWeightMatrixEnvironmentTuple n r z)| ≤
      biasCap ∧
    ∀ k, |outerWeightMatrixEnvironmentOutputAmplitude n r
      (outerWeightMatrixEnvironmentTuple n r z) k| ≤ amplitudeCap}

/-- A raw determinant-and-output-cap chart maps to the covariance chart when
the target and chosen sections have deterministic uniform envelopes. -/
theorem mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_raw_output_caps
    {n : ℕ} (hn : n ≠ 0) (r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htargetCont : Continuous target) (hvCont : ∀ e j, Continuous (v e j))
    (a : Fin 5 → Fin r) (z : InitializationCoordinate n r → ℝ)
    {d T B biasCap targetCap amplitudeCap sectionCap : ℝ}
    (hB : 0 ≤ B) (hbiasCap : 0 ≤ biasCap) (htargetCap : 0 ≤ targetCap)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hsectionCap : 0 ≤ sectionCap)
    (hstandardizedCap : Real.sqrt (n : ℝ) * amplitudeCap ≤ B)
    (htarget : ∀ x, |target x| ≤ targetCap)
    (hsection : ∀ i, ∀ x ∈ Icc (-1 : ℝ) 1,
      |v (outerWeightMatrixEnvironmentTuple n r z) i x| ≤ sectionCap)
    (htrace : (outerWeightVariance r : ℝ) * B ^ 2 *
      ((biasCap + targetCap + (n : ℝ) * amplitudeCap) * sectionCap) ^ 2 ≤ T / 5)
    (hraw : z ∈ initializationEnvironmentDependentFrozenCandidateRawDetOutputCapEvent
      n r M target v a d biasCap amplitudeCap) :
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst) ∈
      initializationEnvironmentDependentFrozenCandidateDetEnergyEvent n r M target v
        (initializationCoordinateCovectorFamily a) d T := by
  rcases hraw with ⟨hdet, hbias, hamplitude⟩
  apply mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_envelopes
    hn r M v htargetCont hvCont a _ hdet hB hbiasCap htargetCap hamplitudeCap hsectionCap
    hstandardizedCap hbias htarget hamplitude hsection htrace

/-- The dynamic covariance-chart failure is contained in the complement of
the raw determinant-and-output-cap chart.  The latter has only one genuinely
analytic component: its displayed determinant floor. -/
theorem
    measure_map_detEnergyEvent_compl_le_raw_output_caps
    {n : ℕ} (hn : n ≠ 0) (r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htargetCont : Continuous target) (hvCont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (a : Fin 5 → Fin r) {d T B biasCap targetCap amplitudeCap sectionCap : ℝ}
    (hB : 0 ≤ B) (hbiasCap : 0 ≤ biasCap) (htargetCap : 0 ≤ targetCap)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hsectionCap : 0 ≤ sectionCap)
    (hstandardizedCap : Real.sqrt (n : ℝ) * amplitudeCap ≤ B)
    (htarget : ∀ x, |target x| ≤ targetCap)
    (hsection : ∀ z i, ∀ x ∈ Icc (-1 : ℝ) 1,
      |v (outerWeightMatrixEnvironmentTuple n r z) i x| ≤ sectionCap)
    (htrace : (outerWeightVariance r : ℝ) * B ^ 2 *
      ((biasCap + targetCap + (n : ℝ) * amplitudeCap) * sectionCap) ^ 2 ≤ T / 5) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst))
        (initializationEnvironmentDependentFrozenCandidateDetEnergyEvent n r M target v
          (initializationCoordinateCovectorFamily a) d T)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentFrozenCandidateRawDetOutputCapEvent
          n r M target v a d biasCap amplitudeCap)ᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let E := initializationEnvironmentDependentFrozenCandidateDetEnergyEvent n r M target v
    (initializationCoordinateCovectorFamily a) d T
  let D := initializationEnvironmentDependentFrozenCandidateRawDetOutputCapEvent
    n r M target v a d biasCap amplitudeCap
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hE : MeasurableSet E := by
    simpa only [E] using
      measurableSet_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
        n r M v htargetCont hvmeas (initializationCoordinateCovectorFamily a) d T
  change μ.map X Eᶜ ≤ μ Dᶜ
  rw [Measure.map_apply hX hE.compl]
  apply measure_mono
  intro z hz hraw
  change X z ∉ E at hz
  apply hz
  simpa only [X, E, D] using
    (mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_raw_output_caps
      hn r M v htargetCont hvCont a z hB hbiasCap htargetCap hamplitudeCap hsectionCap
      hstandardizedCap htarget (hsection z) htrace hraw)

/-- The raw chart that remains after the standardized-amplitude contribution
has been split off.  It asks only for the determinant floor and the five
frozen residual-section energy bounds at the projected outer matrix. -/
def initializationEnvironmentDependentFrozenCandidateRawDetSectionEnergyEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Continuous target) (hv : ∀ e j, Continuous (v e j))
    (d T B : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v
      (initializationCoordinateCovectorFamily a)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)).det ∧
    ∀ i, (outerWeightVariance r : ℝ) * B ^ 2 *
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
          (outerWeightMatrixEnvironmentTuple n r z)
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst target
          (v (outerWeightMatrixEnvironmentTuple n r z) i) htarget (hv _ i)‖ ^ 2 ≤ T / 5}

/-- Outside the existing simultaneous amplitude tail, the raw determinant and
section-energy chart maps into the covariance determinant-energy chart. -/
theorem mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_raw_chart
    {n : ℕ} (hn : n ≠ 0) (r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hv : ∀ e j, Continuous (v e j))
    (a : Fin 5 → Fin r) (z : InitializationCoordinate n r → ℝ) {d T B : ℝ}
    (hB : 0 ≤ B)
    (hraw : z ∈ initializationEnvironmentDependentFrozenCandidateRawDetSectionEnergyEvent
      n r M target v a htarget hv d T B)
    (htail : z ∉ initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) :
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst) ∈
      initializationEnvironmentDependentFrozenCandidateDetEnergyEvent n r M target v
        (initializationCoordinateCovectorFamily a) d T := by
  rcases hraw with ⟨hdet, hsection⟩
  apply mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_amplitude_cap
    hn r M v htarget hv a _ hdet hB
  · exact abs_sqrt_environmentOutputAmplitude_le_of_not_mem_allStandardizedTail n r z htail
  · exact hsection

/-- The covariance-chart failure is bounded by a fully explicit standardized
amplitude tail plus only the raw determinant-and-section-energy failure.  This
is a deterministic probability split; it makes no independence claim between
the projected matrix and the residual-section energies. -/
theorem
    measure_map_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_compl_le_raw_chart
    {n : ℕ} (hn : n ≠ 0) (r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (a : Fin 5 → Fin r) {d T B : ℝ} (hB : 0 ≤ B) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst))
        (initializationEnvironmentDependentFrozenCandidateDetEnergyEvent n r M target v
          (initializationCoordinateCovectorFamily a) d T)ᶜ ≤
      ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationEnvironmentDependentFrozenCandidateRawDetSectionEnergyEvent
            n r M target v a htarget hvcont d T B)ᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let E := initializationEnvironmentDependentFrozenCandidateDetEnergyEvent n r M target v
    (initializationCoordinateCovectorFamily a) d T
  let D := initializationEnvironmentDependentFrozenCandidateRawDetSectionEnergyEvent
    n r M target v a htarget hvcont d T B
  let A := initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hE : MeasurableSet E := by
    simpa only [E] using
      measurableSet_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
        n r M v htarget hvmeas (initializationCoordinateCovectorFamily a) d T
  have hsubset : X ⁻¹' Eᶜ ⊆ A ∪ Dᶜ := by
    intro z hz
    change X z ∉ E at hz
    by_cases htail : z ∈ A
    · exact Set.mem_union_left _ htail
    · apply Set.mem_union_right
      change z ∉ D
      intro hraw
      apply hz
      simpa only [X, E, D] using
        (mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_raw_chart
          hn r M v htarget hvcont a z hB hraw htail)
  have htailReal : μ.real A ≤
      ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
    simpa only [μ, A] using
      initialization_allStandardizedOutputAmplitude_absTail_measure_le n r hn hB
  have htailFinite : μ A ≠ ∞ := MeasureTheory.measure_ne_top _ _
  have htail : μ A ≤
      ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal htailFinite]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using htailReal)
  change μ.map X Eᶜ ≤ ENNReal.ofReal (∑ _k : Fin n,
    2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) + μ Dᶜ
  rw [Measure.map_apply hX hE.compl]
  calc
    μ (X ⁻¹' Eᶜ) ≤ μ (A ∪ Dᶜ) := measure_mono hsubset
    _ ≤ μ A + μ Dᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) +
        μ Dᶜ := add_le_add htail le_rfl

/-- A positive semidefinite dynamic covariance matrix with a determinant and
trace margin has a concrete orthonormal eigenfamily with the standard
five-dimensional eigenvalue floor. -/
theorem
    exists_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_eigenfamily
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hG : (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).PosSemidef)
    {d T : ℝ}
    (hdet : d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).det)
    (htrace : (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).trace ≤ T)
    (hT : 0 < T) :
    ∃ b : Fin 5 → EuclideanSpace ℝ (Fin 5), ∃ lambda : Fin 5 → ℝ,
      Orthonormal ℝ b ∧
        (∀ i,
          (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
            n r M target v u ep).toEuclideanLin (b i) = lambda i • b i) ∧
        ∀ i, d / T ^ 4 ≤ lambda i := by
  let G := initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
    n r M target v u ep
  refine ⟨fun i ↦ hG.isHermitian.eigenvectorBasis i,
    fun i ↦ hG.isHermitian.eigenvalues i, ?_, ?_, ?_⟩
  · exact hG.isHermitian.eigenvectorBasis.orthonormal
  · intro i
    change G.toEuclideanLin (hG.isHermitian.eigenvectorBasis i) =
      hG.isHermitian.eigenvalues i • hG.isHermitian.eigenvectorBasis i
    rw [Matrix.toLpLin_apply, ← WithLp.toLp_smul]
    congr 1
    exact hG.isHermitian.mulVec_eigenvectorBasis i
  · intro i
    exact Matrix.eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper
      G hG hdet htrace hT i

/-- The Euclidean conditional kernel is obtained from the already-established
score-family conditional kernel by the canonical finite-dimensional
equivalence. -/
noncomputable def initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) :
    Kernel (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
      (EuclideanSpace ℝ (Fin 5)) :=
  ((((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
    Kernel.deterministic
      (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
        n r M 5 target v u)
      (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
        n r M 5 v htarget hvmeas u)).snd) ⊗ₖ
    Kernel.deterministic
      (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
        n r M 5 target v u)
      (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
        n r M 5 v htarget hvmeas u)).snd) ⊗ₖ
    Kernel.deterministic
      (fun ex : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin 5 → ℝ) ↦ (EuclideanSpace.equiv (Fin 5) ℝ).symm ex.2)
      (by fun_prop)).snd

theorem initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_isMarkovKernel
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) :
    IsMarkovKernel
      (initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
        n r M target v htarget hvmeas u) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  dsimp [initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel]
  infer_instance

/-- A general covariance certificate for the dynamic five-score fiber.  The
covariance representation is stated in Euclidean coordinates, exactly as
required by `measure_norm_const_add_le_of_hilbertGaussian_eigenfamily`.

The Gaussianity of the fiber is derived below from the normal-response kernel
factorization.  Thus the certificate contains only the genuinely analytic
covariance-eigenfamily margin. -/
structure HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) (sigma : ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))) : Prop where
  covariance_eigenfamily : ∀ ep ∈ E,
    ∃ K : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] EuclideanSpace ℝ (Fin 5),
      ∃ b : Fin 5 → EuclideanSpace ℝ (Fin 5), ∃ lambda : Fin 5 → ℝ,
        (∀ a c : EuclideanSpace ℝ (Fin 5),
          cov[fun x ↦ inner ℝ a x, fun x ↦ inner ℝ c x;
            initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
              n r M target v htarget hvmeas u ep] =
            inner ℝ a (K c)) ∧
        Orthonormal ℝ b ∧
        (∀ i, K (b i) = lambda i • b i) ∧
        ∀ i, sigma ^ 2 ≤ lambda i

/-- Determinant and trace data for the displayed covariance matrix instantiate
the general eigenfamily certificate once its finite-coordinate covariance
representation has been supplied.  The representation is separated because it
is measure-theoretic bookkeeping, while positivity and the determinant margin
are the genuine chart analysis. -/
theorem hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_matrix_margin
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {sigma d T : ℝ}
    (hcovariance : ∀ ep ∈ E, ∀ a c : EuclideanSpace ℝ (Fin 5),
      cov[fun x ↦ inner ℝ a x, fun x ↦ inner ℝ c x;
        initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
          n r M target v htarget hvmeas u ep] =
        inner ℝ a
          ((initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
            n r M target v u ep).toEuclideanLin c))
    (hpos : ∀ ep ∈ E,
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).PosSemidef)
    (hdet : ∀ ep ∈ E,
      d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).det)
    (htrace : ∀ ep ∈ E,
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ d / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E := by
  refine { covariance_eigenfamily := ?_ }
  intro ep hep
  obtain ⟨b, lambda, hb, heigen, hlower⟩ :=
    exists_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_eigenfamily
      n r M target v u ep (hpos ep hep) (hdet ep hep) (htrace ep hep) hT
  refine ⟨(initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
    n r M target v u ep).toEuclideanLin, b, lambda, ?_, hb, heigen, ?_⟩
  · exact hcovariance ep hep
  · intro i
    exact hsigma.trans (hlower i)

/-- The Euclidean dynamic candidate has the conditional law obtained by the
canonical finite-dimensional postcomposition of the score-family law. -/
theorem initializationEnvironmentDependentFrozenCandidateEuclidean_hasCondDistrib
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) :
    HasCondDistrib
      (initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean n r M target v u)
      (fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      (initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
        n r M target v htarget hvmeas u)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  have hEuclidean :
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean n r M target v u =
        (fun ω ↦ WithLp.toLp 2
          (initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
            n r M 5 target v u ω)) := by
    funext z
    ext i
    exact initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean_apply
      n r M target v u z i
  convert (initializationEnvironmentDependentFrozenCandidate_hasCondDistrib
      n r M 5 v htarget hvcont hvmeas u).parametric_map
      (fun ex : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
        (Fin 5 → ℝ) ↦ (EuclideanSpace.equiv (Fin 5) ℝ).symm ex.2)
      ((EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
        measurable_snd) using 1 <;>
      simp [initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean,
        initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel,
        Function.comp_def]
  · exact hEuclidean

/-- Every Euclidean dynamic-candidate fiber is Gaussian.  This is a formal
consequence of the normal-response-plus-translation factorization, so it is
not an additional covariance-certificate hypothesis. -/
theorem initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_hasGaussianLaw
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    HasGaussianLaw id
      (initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
        n r M target v htarget hvmeas u ep) := by
  let κ :=
    ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 v htarget hvmeas u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 v htarget hvmeas u)).snd
  let L : (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap
  rw [initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel,
    Kernel.compProd_deterministic_snd_apply]
  have hGaussian : HasGaussianLaw id (κ ep) := by
    simpa only [κ] using
      initializationEnvironmentDependentFrozenHiddenTaylorParametricScoreFamilyKernel_hasGaussianLaw
        n r M 5 v htarget hvmeas u ep
  let _ : IsGaussian (κ ep) := by
    simpa only [Measure.map_id] using hGaussian.isGaussian_map
  exact (isGaussian_map_of_measurable L.measurable).hasGaussianLaw_id

/-- The Euclidean conditional kernel has the displayed matrix as its literal
coordinate covariance matrix. -/
theorem
initializationEnvironmentDependentFrozenCandidateEuclideanKernel_coordinate_covariance
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (i j : Fin 5) :
    cov[(fun x : EuclideanSpace ℝ (Fin 5) ↦ x i),
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ x j);
      initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
        n r M target v htarget hvmeas u ep] =
      initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep i j := by
  let κ :=
    ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 v htarget hvmeas u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 v htarget hvmeas u)).snd
  let L : (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap
  rw [initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel,
    Kernel.compProd_deterministic_snd_apply]
  calc
    cov[(fun x : EuclideanSpace ℝ (Fin 5) ↦ x i),
        (fun x : EuclideanSpace ℝ (Fin 5) ↦ x j); (κ ep).map L] =
        cov[(fun y : Fin 5 → ℝ ↦ (L y) i),
          (fun y : Fin 5 → ℝ ↦ (L y) j); κ ep] :=
      covariance_map
        ((PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i).measurable.aestronglyMeasurable)
        ((PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) j).measurable.aestronglyMeasurable)
        L.measurable.aemeasurable
    _ = cov[(fun y : Fin 5 → ℝ ↦ y i), (fun y : Fin 5 → ℝ ↦ y j); κ ep] := by
      rfl
    _ = initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep i j := by
      simpa only [κ] using
        initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_apply
          n r M v htarget hvmeas u ep i j

/-- The concrete dynamic covariance matrix represents covariance of every
Euclidean linear functional of the selected Gaussian fiber. -/
theorem initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_covariance
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (a b : EuclideanSpace ℝ (Fin 5)) :
    cov[fun x ↦ inner ℝ a x, fun x ↦ inner ℝ b x;
      initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
        n r M target v htarget hvmeas u ep] =
      inner ℝ a
        ((initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
          n r M target v u ep).toEuclideanLin b) := by
  let hcoordinate :=
    initializationEnvironmentDependentFrozenCandidateEuclideanKernel_coordinate_covariance
      n r M v htarget hvmeas u ep
  simpa only [Function.id_def] using
    covariance_inner_euclidean_eq_matrix_toEuclideanLin
      id
      (initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_hasGaussianLaw
        n r M v htarget hvmeas u ep)
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep)
      hcoordinate
      a b

/-- The displayed dynamic covariance matrix is positive semidefinite on every
fiber.  This is a formal consequence of its proved Gaussian covariance
representation, not an analytic chart hypothesis. -/
theorem posSemidef_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M target v u ep).PosSemidef := by
  apply posSemidef_matrix_of_gaussian_covariance_representation id
    (initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_hasGaussianLaw
      n r M v htarget hvmeas u ep)
  intro a b
  simpa only [Function.id_def] using
    (initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_covariance
      n r M v htarget hvmeas u ep a b)

/-- The concrete dynamic covariance formula discharges the representation
premise of the determinant-to-eigenfamily constructor.  Hence only positive
semidefiniteness and determinant/trace margins remain as inputs on the chart
event. -/
theorem
    hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_concrete_matrix_margin
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {sigma d T : ℝ}
    (hpos : ∀ ep ∈ E,
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).PosSemidef)
    (hdet : ∀ ep ∈ E,
      d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).det)
    (htrace : ∀ ep ∈ E,
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ d / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E := by
  apply hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_matrix_margin
    n r M v htarget hvmeas u E
  · intro ep hep a b
    exact initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_covariance
      n r M v htarget hvmeas u ep a b
  · exact hpos
  · exact hdet
  · exact htrace
  · exact hT
  · exact hsigma

/-- Determinant and trace margins alone give the concrete covariance
certificate: positive semidefiniteness is now supplied by the Gaussian
covariance representation. -/
theorem
    hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_concrete_det_trace_margin
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {sigma d T : ℝ}
    (hdet : ∀ ep ∈ E,
      d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).det)
    (htrace : ∀ ep ∈ E,
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ d / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E := by
  apply hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_concrete_matrix_margin
    n r M v htarget hvmeas u E
  · intro ep _
    exact posSemidef_initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
      n r M v htarget hvmeas u ep
  · exact hdet
  · exact htrace
  · exact hT
  · exact hsigma

/-- On the canonical determinant/trace margin event, the concrete Gaussian
covariance route supplies its eigenfamily certificate without further chart
measurability or positivity assumptions. -/
theorem
    hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_det_trace_margin_event
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) {sigma d T : ℝ}
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ d / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma
        (initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
          n r M target v u d T) := by
  apply
    hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_concrete_det_trace_margin
      n r M v htarget hvmeas u
      (initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
        n r M target v u d T)
  · intro ep hep
    exact hep.1
  · intro ep hep
    exact hep.2
  · exact hT
  · exact hsigma

/-- The unprojected diagonal-energy chart event already contains all data
needed for the covariance certificate: its trace conclusion is deterministic
projection contraction. -/
theorem
    hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_det_energy_event
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) {sigma d T : ℝ}
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ d / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma
        (initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
          n r M target v u d T) := by
  apply
    hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_concrete_det_trace_margin
      n r M v htarget hvmeas u
      (initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
        n r M target v u d T)
  · intro ep hep
    exact hep.1
  · intro ep hep
    exact initializationEnvironmentDependentFrozenCandidateCovariance_trace_le_of_energy
      n r M target v u ep hep.2
  · exact hT
  · exact hsigma

/-- The covariance-eigenfamily certificate gives a Euclidean dynamic-candidate
small-ball estimate after charging only the complement of the exposed
chart-good event. -/
theorem measure_initializationEnvironmentDependentFrozenCandidateEuclidean_norm_le_of_covariance
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {sigma t : ℝ} (hsigma : 0 < sigma)
    (hcertificate : HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean
        n r M target v u z‖ ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let Y := initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean
    n r M target v u
  let κ := initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
    n r M target v htarget hvmeas u
  let B : Set (EuclideanSpace ℝ (Fin 5)) := {x | ‖x‖ ≤ t}
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  let _ : IsMarkovKernel κ := by
    exact initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_isMarkovKernel
      n r M target v htarget hvmeas u
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      (initializationEnvironmentDependentFrozenCandidateEuclidean_hasCondDistrib
        n r M v htarget hvcont hvmeas u)
  have hB : MeasurableSet B := by
    exact measurableSet_le continuous_norm.measurable measurable_const
  have hkernel : ∀ ep ∈ E, κ ep B ≤ c := by
    intro ep hep
    obtain ⟨K, b, lambda, hcovariance, hb, heigen, hlower⟩ :=
      hcertificate.covariance_eigenfamily ep hep
    simpa only [κ, B, c, zero_add, id_eq] using
      measure_norm_const_add_le_of_hilbertGaussian_eigenfamily
        (0 : EuclideanSpace ℝ (Fin 5))
        (initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_hasGaussianLaw
          n r M v htarget hvmeas u ep)
        K hcovariance b hb lambda heigen hsigma hlower
  have hmeasure := HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    hcond hE hB hkernel
  change μ (Y ⁻¹' B) ≤ μ.map X Eᶜ + c
  exact hmeasure

/-- The conditional covariance small ball can be localized to an arbitrary
raw good event when its points outside `bad` already lie in the covariance
chart.  This is the form needed when the Taylor comparison has supplied the
outer good-event split, so a chart failure must not be charged separately. -/
theorem measure_environmentDependentFrozenCandidateEuclidean_norm_inter_le_of_covariance
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {sigma t : ℝ} (hsigma : 0 < sigma)
    (hcertificate : HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E)
    (good bad : Set (InitializationCoordinate n r → ℝ))
    (hcover : ∀ z ∈ good, z ∈ bad ∨
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ‖initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean
        n r M target v u z‖ ≤ t} ∩ good) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) bad +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let Y := initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean
    n r M target v u
  let κ := initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel
    n r M target v htarget hvmeas u
  let B : Set (EuclideanSpace ℝ (Fin 5)) := {x | ‖x‖ ≤ t}
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  let _ : IsMarkovKernel κ := by
    exact initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_isMarkovKernel
      n r M target v htarget hvmeas u
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      (initializationEnvironmentDependentFrozenCandidateEuclidean_hasCondDistrib
        n r M v htarget hvcont hvmeas u)
  have hB : MeasurableSet B := by
    exact measurableSet_le continuous_norm.measurable measurable_const
  have hkernel : ∀ ep ∈ E, κ ep B ≤ c := by
    intro ep hep
    obtain ⟨K, b, lambda, hcovariance, hb, heigen, hlower⟩ :=
      hcertificate.covariance_eigenfamily ep hep
    simpa only [κ, B, c, zero_add, id_eq] using
      measure_norm_const_add_le_of_hilbertGaussian_eigenfamily
        (0 : EuclideanSpace ℝ (Fin 5))
        (initializationEnvironmentDependentFrozenCandidateEuclideanConditionalKernel_hasGaussianLaw
          n r M v htarget hvmeas u ep)
        K hcovariance b hb lambda heigen hsigma hlower
  have hcover' : ∀ z ∈ good, z ∈ bad ∨ X z ∈ E := by
    intro z hz
    simpa only [X] using hcover z hz
  change μ (Y ⁻¹' B ∩ good) ≤ μ bad + c
  exact HasCondDistrib.measure_preimage_inter_le_measure_add_of_cover_on
    hcond hE hB hkernel hcover'

/-- A coordinatewise radius-`t` box for the dynamic candidate lies in the
Euclidean ball of radius `sqrt 5 * t`. -/
theorem initializationEnvironmentDependentFrozenCandidateEuclidean_norm_le_sqrt_five_mul_of_abs_le
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ) (z : InitializationCoordinate n r → ℝ)
    {t : ℝ} (ht : 0 ≤ t)
    (hbox : ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v u z i| ≤ t) :
    ‖initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean n r M target v u z‖ ≤
      Real.sqrt (5 : ℝ) * t := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ht)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, (initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean
      n r M target v u z i) ^ 2 =
        ∑ i, (initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean_apply]
    _ ≤ ∑ _ : Fin 5, t ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) ht).mpr (hbox i)
    _ = (Real.sqrt (5 : ℝ) * t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
      norm_num

/-- The eventwise general covariance certificate consequently gives the usual
five-score box tail, with no diagonal covariance requirement. -/
theorem measure_initializationEnvironmentDependentFrozenCandidate_finFive_abs_le_of_covariance
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {sigma t : ℝ} (ht : 0 ≤ t) (hsigma : 0 < sigma)
    (hcertificate : HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let Y := initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean
    n r M target v u
  have hsubset :
      {z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ⊆
        {z | ‖Y z‖ ≤ Real.sqrt (5 : ℝ) * t} := by
    intro z hz
    exact initializationEnvironmentDependentFrozenCandidateEuclidean_norm_le_sqrt_five_mul_of_abs_le
      n r M target v u z ht hz
  calc
    μ {z | ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v u z i| ≤ t} ≤
        μ {z | ‖Y z‖ ≤ Real.sqrt (5 : ℝ) * t} := measure_mono hsubset
    _ ≤ μ.map X Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
      simpa only [μ, X, Y] using
        (measure_initializationEnvironmentDependentFrozenCandidateEuclidean_norm_le_of_covariance
          n r M v htarget hvcont hvmeas u E hE hsigma hcertificate
          (t := Real.sqrt (5 : ℝ) * t))

/-- The five-score covariance small ball inherits the localized raw-event
form of the Euclidean estimate. -/
theorem measure_environmentDependentFrozenCandidate_finFive_abs_inter_le_of_covariance
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {sigma t : ℝ} (ht : 0 ≤ t) (hsigma : 0 < sigma)
    (hcertificate : HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E)
    (good bad : Set (InitializationCoordinate n r → ℝ))
    (hcover : ∀ z ∈ good, z ∈ bad ∨
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ∩ good) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) bad +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let Y := initializationEnvironmentDependentFrozenHiddenTaylorCandidateEuclidean
    n r M target v u
  have hsubset :
      ({z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ∩ good) ⊆
        ({z | ‖Y z‖ ≤ Real.sqrt (5 : ℝ) * t} ∩ good) := by
    intro z hz
    refine ⟨?_, hz.2⟩
    exact
      initializationEnvironmentDependentFrozenCandidateEuclidean_norm_le_sqrt_five_mul_of_abs_le
        n r M target v u z ht hz.1
  calc
    μ ({z | ∀ i,
      |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
        n r M 5 target v u z i| ≤ t} ∩ good) ≤
        μ ({z | ‖Y z‖ ≤ Real.sqrt (5 : ℝ) * t} ∩ good) := measure_mono hsubset
    _ ≤ μ bad +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
      simpa only [μ, Y] using
        (measure_environmentDependentFrozenCandidateEuclidean_norm_inter_le_of_covariance
          n r M v htarget hvcont hvmeas u E hE hsigma hcertificate good bad hcover
          (t := Real.sqrt (5 : ℝ) * t))

/-- The canonical determinant/trace margin event supplies the five-score
small-ball bound directly.  This is the sole probabilistic interface left for
the analytic chart estimate. -/
theorem
    measure_initializationEnvironmentDependentFrozenCandidate_finFive_abs_le_of_margin_event
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) {sigma d T t : ℝ}
    (ht : 0 ≤ t) (hT : 0 < T) (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ d / T ^ 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst))
        (initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
          n r M target v u d T)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  apply measure_initializationEnvironmentDependentFrozenCandidate_finFive_abs_le_of_covariance
    n r M v htarget hvcont hvmeas u
    (initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
      n r M target v u d T)
  · exact measurableSet_initializationEnvironmentDependentFrozenCandidateDetTraceMarginEvent
      n r M v htarget hvmeas u d T
  · exact ht
  · exact hsigma
  · exact
      hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_det_trace_margin_event
        n r M v htarget hvmeas u hT hsigmaSq

/-- The same small-ball interface with the trace condition discharged by the
five unprojected coefficient-energy bounds. -/
theorem
    measure_initializationEnvironmentDependentFrozenCandidate_finFive_abs_le_of_det_energy_event
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ) {sigma d T t : ℝ}
    (ht : 0 ≤ t) (hT : 0 < T) (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ d / T ^ 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v u z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst))
        (initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
          n r M target v u d T)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t))) ^ 5 := by
  apply measure_initializationEnvironmentDependentFrozenCandidate_finFive_abs_le_of_covariance
    n r M v htarget hvcont hvmeas u
    (initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
      n r M target v u d T)
  · exact
      measurableSet_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
        n r M v htarget hvmeas u d T
  · exact ht
  · exact hsigma
  · exact
      hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_det_energy_event
        n r M v htarget hvmeas u hT hsigmaSq

end

end MMNNTrain
