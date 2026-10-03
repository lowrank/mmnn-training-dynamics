import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramQuadraticMarginDeterminant
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorEigenfamilySmallBall
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-!
The economical deterministic determinant route for the literal adaptive
five-score covariance.

Its covariance is a scalar multiple of the Hadamard product of two Gram
matrices: the five coefficient rows and the five normal-projected covectors.
It is neither valid nor necessary to make either family pairwise orthogonal.
Instead, a spectral floor on the coefficient Gram and five diagonal lower
bounds on the normal Gram give a covariance quadratic margin by the Schur
product theorem.  The only probabilistic work left by this file is to obtain
those two margins on one measurable environment event.
-/

namespace MMNNTrain

open scoped Matrix
open Matrix

noncomputable section

/-- A coefficient-Gram spectral floor and diagonal lower bounds on a second
Gram give a quadratic lower margin for their Hadamard product.  This is the
finite-dimensional Schur mechanism which replaces an unjustified
off-diagonal-orthogonality condition. -/
theorem finiteFive_hadamard_gram_quadratic_margin
    (A : Matrix (Fin 5) (Fin 5) ℝ)
    (q : Fin 5 → EuclideanSpace ℝ (Fin r))
    {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : (A - a • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (hdiag : ∀ i, b ≤ ‖q i‖ ^ 2) :
    ∀ x : Fin 5 → ℝ,
      a * b * dotProduct x x ≤
        dotProduct x (Matrix.mulVec (Matrix.hadamard A (Matrix.gram ℝ q)) x) := by
  let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.gram ℝ q
  let D : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.diagonal fun i ↦ B i i - b
  let R : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.hadamard (A - a • (1 : Matrix (Fin 5) (Fin 5) ℝ)) B + a • D
  have hB : B.PosSemidef := by
    exact Matrix.posSemidef_gram ℝ q
  have hD : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    change b ≤ B i i
    simpa only [B, Matrix.gram_apply, real_inner_self_eq_norm_sq] using hdiag i
  have hR : R.PosSemidef := by
    exact (hA.hadamard hB).add (hD.smul ha)
  have hdecomposition :
      Matrix.hadamard A B = (a * b) • (1 : Matrix (Fin 5) (Fin 5) ℝ) + R := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [R, D, Matrix.hadamard_apply]
      ring
    · simp [R, D, Matrix.hadamard_apply, hij]
  intro x
  calc
    a * b * dotProduct x x =
        dotProduct x (Matrix.mulVec ((a * b) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) x) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    _ ≤ dotProduct x
        (Matrix.mulVec ((a * b) • (1 : Matrix (Fin 5) (Fin 5) ℝ) + R) x) := by
      rw [Matrix.add_mulVec, dotProduct_add]
      exact le_add_of_nonneg_right (hR.dotProduct_mulVec_nonneg x)
    _ = dotProduct x (Matrix.mulVec (Matrix.hadamard A B) x) := by
      rw [hdecomposition]

/-- The same Schur mechanism gives the determinant lower bound required by
the existing covariance-eigenfamily construction. -/
theorem finiteFive_hadamard_gram_det_lower_of_margin
    (A : Matrix (Fin 5) (Fin 5) ℝ)
    (q : Fin 5 → EuclideanSpace ℝ (Fin r))
    {sigma a b : ℝ}
    (hsigma : 0 ≤ sigma) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : (A - a • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (hdiag : ∀ i, b ≤ ‖q i‖ ^ 2) :
    (sigma * a * b) ^ 5 ≤
      (sigma • (Matrix.hadamard A (Matrix.gram ℝ q))).det := by
  let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.gram ℝ q
  have hApos : A.PosSemidef := by
    have hscalar : (a • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul ha
    have hsum : (A - a • (1 : Matrix (Fin 5) (Fin 5) ℝ) +
        a • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef := hA.add hscalar
    simpa only [sub_add_cancel] using hsum
  have hB : B.PosSemidef := by
    exact Matrix.posSemidef_gram ℝ q
  have hhadamard : (Matrix.hadamard A B).PosSemidef := hApos.hadamard hB
  have hcovariance : (sigma • (Matrix.hadamard A B)).PosSemidef := hhadamard.smul hsigma
  have hquadratic : ∀ x : Fin 5 → ℝ,
      sigma * a * b * dotProduct x x ≤
        dotProduct x (Matrix.mulVec (sigma • (Matrix.hadamard A B)) x) := by
    intro x
    calc
      sigma * a * b * dotProduct x x =
          sigma * (a * b * dotProduct x x) := by ring
      _ ≤ sigma * dotProduct x (Matrix.mulVec (Matrix.hadamard A B) x) :=
        mul_le_mul_of_nonneg_left
          (finiteFive_hadamard_gram_quadratic_margin A q ha hb hA hdiag x) hsigma
      _ = dotProduct x (Matrix.mulVec (sigma • (Matrix.hadamard A B)) x) := by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact finiteFiveGram_det_lower_of_quadratic_margin
    (sigma • (Matrix.hadamard A B)) hcovariance
    (mul_nonneg (mul_nonneg hsigma ha) hb) hquadratic

/-- A quadratic lower margin is equivalently a positive-semidefinite lower
matrix bound. This small adapter lets the existing determinant/trace spectral
estimate supply the coefficient hypothesis of the Schur route. -/
theorem finiteFive_posSemidef_sub_smul_one_of_quadratic_margin
    (G : Matrix (Fin 5) (Fin 5) ℝ) (hG : G.PosSemidef) (gamma : ℝ)
    (hquadratic : ∀ x : Fin 5 → ℝ,
      gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec G x)) :
    (G - gamma • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact hG.isHermitian.sub
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all gamma))
  · intro x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul]
    exact sub_nonneg.mpr (by
      simpa only [smul_eq_mul, TrivialStar.star_trivial] using hquadratic x)

/-- The five literal coefficient rows of the environment-selected frozen
candidate covariance. -/
def initializationEnvironmentDependentFrozenCandidateCoefficientMatrix
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Matrix (Fin 5) (Fin n) ℝ :=
  fun i k ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
    ep.2 target v i k

/-- The coefficient Gram is the row Gram of the literal finite coefficient
matrix. -/
def initializationEnvironmentDependentFrozenCandidateCoefficientGram
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∑ k,
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1 ep.2
      target v i k *
    outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1 ep.2
      target v j k

theorem initializationEnvironmentDependentFrozenCandidateCoefficientGram_eq_matrix_mul_transpose
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep =
      initializationEnvironmentDependentFrozenCandidateCoefficientMatrix n r M target v ep *
        Matrix.transpose
          (initializationEnvironmentDependentFrozenCandidateCoefficientMatrix n r M target v ep) := by
  rfl

/-- The literal coefficient row Gram is positive semidefinite before any
probability estimate. -/
theorem posSemidef_initializationEnvironmentDependentFrozenCandidateCoefficientGram
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram
      n r M target v ep).PosSemidef := by
  rw [initializationEnvironmentDependentFrozenCandidateCoefficientGram_eq_matrix_mul_transpose]
  simpa using Matrix.posSemidef_self_mul_conjTranspose
    (initializationEnvironmentDependentFrozenCandidateCoefficientMatrix n r M target v ep)

/-- A coefficient determinant floor and trace ceiling give the exact
coefficient spectral floor consumed by the Schur determinant reduction. -/
theorem initializationEnvironmentDependentFrozenCandidateCoefficientGram_shift_posSemidef
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {d T : ℝ}
    (hdet : d ≤
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep).det)
    (htrace :
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram
        n r M target v ep).trace ≤ T)
    (hT : 0 < T) :
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep -
      (d / T ^ 4) • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef := by
  apply finiteFive_posSemidef_sub_smul_one_of_quadratic_margin
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep)
    (posSemidef_initializationEnvironmentDependentFrozenCandidateCoefficientGram
      n r M target v ep)
  intro x
  exact Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep)
    (posSemidef_initializationEnvironmentDependentFrozenCandidateCoefficientGram
      n r M target v ep) hdet htrace hT x

/-- The five literal normal-projected covectors occurring in the adaptive
covariance chart. -/
def initializationEnvironmentDependentFrozenCandidateNormalCovectors
    (n r M : ℕ) (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Fin 5 → EuclideanSpace ℝ (Fin r) :=
  fun i ↦ outerWeightNormalProjection r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
    ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))

/-- The literal adaptive covariance is exactly the outer-weight variance
times the Hadamard product of its coefficient and normal-covector Grams. -/
theorem initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_eq_smul_hadamard
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v u ep =
      (outerWeightVariance r : ℝ) •
        (Matrix.hadamard
          (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep)
          (Matrix.gram ℝ
            (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep))) := by
  ext i j
  simp only [initializationEnvironmentDependentFrozenCandidateCovarianceMatrix,
    initializationEnvironmentDependentFrozenCandidateCoefficientGram,
    initializationEnvironmentDependentFrozenCandidateNormalCovectors,
    Matrix.smul_apply, Matrix.hadamard_apply, Matrix.gram_apply, smul_eq_mul]
  ring

/-- A coefficient-Gram spectral floor together with five normal-projection
diagonal floors lower-bounds the determinant of the *literal* adaptive
covariance.  Thus the analytic tail may target these simpler quantities;
no coordinate orthogonality or independent-row assertion is used. -/
theorem initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_det_lower_of_schur_margin
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcoefficient :
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep -
        a • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (hnormal : ∀ i,
      b ≤ ‖initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep i‖ ^ 2) :
    ((outerWeightVariance r : ℝ) * a * b) ^ 5 ≤
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).det := by
  have hvariance : 0 ≤ (outerWeightVariance r : ℝ) := by positivity
  rw [initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_eq_smul_hadamard]
  exact finiteFive_hadamard_gram_det_lower_of_margin
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep)
    (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep)
    hvariance ha hb hcoefficient hnormal

/- A Schur margin also gives the quadratic form estimate directly.  Keeping
this form avoids passing through a determinant when the downstream argument
only needs covariance coercivity. -/
theorem
    initializationEnvironmentDependentFrozenCandidateCovariance_quadratic_lower_of_schur_margin
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcoefficient :
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep -
        a • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (hnormal : ∀ i,
      b ≤ ‖initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep i‖ ^ 2) :
    ∀ x : Fin 5 → ℝ,
      ((outerWeightVariance r : ℝ) * a * b) * dotProduct x x ≤
        dotProduct x (Matrix.mulVec
          (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
            n r M target v u ep) x) := by
  intro x
  rw [initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_eq_smul_hadamard]
  have hvariance : 0 ≤ (outerWeightVariance r : ℝ) := by positivity
  have hmargin := finiteFive_hadamard_gram_quadratic_margin
    (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep)
    (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep)
    ha hb hcoefficient hnormal x
  calc
    ((outerWeightVariance r : ℝ) * a * b) * dotProduct x x =
        (outerWeightVariance r : ℝ) * (a * b * dotProduct x x) := by ring
    _ ≤ (outerWeightVariance r : ℝ) *
        dotProduct x (Matrix.mulVec
          (Matrix.hadamard
            (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep)
            (Matrix.gram ℝ
              (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep))) x) :=
      mul_le_mul_of_nonneg_left hmargin hvariance
    _ = dotProduct x (Matrix.mulVec
        ((outerWeightVariance r : ℝ) •
          (Matrix.hadamard
            (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep)
            (Matrix.gram ℝ
              (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u
                ep)))) x) := by
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/- The same estimate is a literal positive-semidefinite lower bound on the
covariance matrix, which is the finite-dimensional spectral input used by a
future singular-value or eigenfamily argument. -/
theorem
    initializationEnvironmentDependentFrozenCandidateCovariance_shift_posSemidef_of_schur_margin
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcoefficient :
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep -
        a • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (hnormal : ∀ i,
      b ≤ ‖initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep i‖ ^ 2) :
    (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep -
      ((outerWeightVariance r : ℝ) * a * b) • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef := by
  rw [initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_eq_smul_hadamard]
  have hvariance : 0 ≤ (outerWeightVariance r : ℝ) := by positivity
  have hA := posSemidef_initializationEnvironmentDependentFrozenCandidateCoefficientGram
    n r M target v ep
  have hB : (Matrix.gram ℝ
      (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep)).PosSemidef :=
    Matrix.posSemidef_gram ℝ _
  apply finiteFive_posSemidef_sub_smul_one_of_quadratic_margin
    ((outerWeightVariance r : ℝ) •
      (Matrix.hadamard
        (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep)
        (Matrix.gram ℝ
          (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep))))
    ((hA.hadamard hB).smul hvariance)
    ((outerWeightVariance r : ℝ) * a * b)
  simpa only [initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_eq_smul_hadamard] using
    (initializationEnvironmentDependentFrozenCandidateCovariance_quadratic_lower_of_schur_margin
      n r M target v u ep ha hb hcoefficient hnormal)

/-- The coefficient side of the Schur margin needs only the familiar finite
Gram determinant/trace certificate. The remaining lower input is therefore
solely the five normal-projection diagonal floors. -/
theorem
    initializationEnvironmentDependentFrozenCandidateCovariance_det_lower_of_coeff_det_trace
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {d T b : ℝ}
    (hd : 0 ≤ d)
    (hdet : d ≤
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep).det)
    (htrace :
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram
        n r M target v ep).trace ≤ T)
    (hT : 0 < T) (hb : 0 ≤ b)
    (hnormal : ∀ i,
      b ≤ ‖initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep i‖ ^ 2) :
    ((outerWeightVariance r : ℝ) * (d / T ^ 4) * b) ^ 5 ≤
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).det := by
  apply initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_det_lower_of_schur_margin
    n r M target v u ep
  · exact div_nonneg hd (pow_nonneg hT.le _)
  · exact hb
  · exact initializationEnvironmentDependentFrozenCandidateCoefficientGram_shift_posSemidef
      n r M target v ep hdet htrace hT
  · exact hnormal

/-- The Schur margin can be fed directly into the existing conditional
Gaussian five-score certificate.  The upper trace input remains the already
economical coefficient-energy bound, so the moving normal subspace appears
only in the five diagonal lower floors. -/
theorem hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_schur_margin
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {sigma a b T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcoefficient : ∀ ep ∈ E,
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep -
        a • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (hnormal : ∀ ep ∈ E, ∀ i,
      b ≤ ‖initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep i‖ ^ 2)
    (henergy : ∀ ep ∈ E, ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) *
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (u i)‖ ^ 2 ≤ T / 5)
    (hT : 0 < T)
    (hsigma : sigma ^ 2 ≤ ((outerWeightVariance r : ℝ) * a * b) ^ 5 / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E := by
  apply
    hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_concrete_det_trace_margin
      n r M v htarget hvmeas u E
  · intro ep hep
    exact
      initializationEnvironmentDependentFrozenCandidateCovarianceMatrix_det_lower_of_schur_margin
        n r M target v u ep ha hb (hcoefficient ep hep) (hnormal ep hep)
  · intro ep hep
    exact initializationEnvironmentDependentFrozenCandidateCovariance_trace_le_of_energy
      n r M target v u ep (henergy ep hep)
  · exact hT
  · exact hsigma

end

end MMNNTrain
