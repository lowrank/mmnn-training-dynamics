import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreFiveProjectionQuadraticSmallBall
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Covariance matrix of the exact-score Gaussian linear part

For a fixed non-amplitude environment, the five exact-score linear
projections are functions of the standardized output-amplitude block. Their
covariance matrix is exactly one third of the Gram matrix of the five
amplitude covectors. The determinant theorem for the compactified candidate
instead concerns conditional normal outer-weight coordinates; this file does
not identify those two covariance matrices.
-/

namespace MMNNTrain

noncomputable section

/-- The five coefficient vectors of the exact-score linear Gaussian map. -/
def exactScoreFiveProjectionLinearCovectorFamily {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) : Fin 5 → InitialAmplitudeEuclideanSpace n :=
  fun j ↦ exactScoreProjectedLinearCovector e target v (w j)

/-- The covariance matrix of the exact-score linear Gaussian part. The factor
`1 / 3` is the variance of each standardized output-amplitude coordinate. -/
def exactScoreFiveProjectionLinearCovarianceMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 3 : ℝ) • Matrix.gram ℝ
    (exactScoreFiveProjectionLinearCovectorFamily e target v w)

/-- Each covariance entry is the scaled inner product of the corresponding
exact-score amplitude covectors. -/
theorem exactScoreFiveProjectionLinearCovarianceMatrix_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) (i j : Fin 5) :
    exactScoreFiveProjectionLinearCovarianceMatrix e target v w i j =
      (1 / 3 : ℝ) * inner ℝ
        (exactScoreProjectedLinearCovector e target v (w i))
        (exactScoreProjectedLinearCovector e target v (w j)) := by
  simp [exactScoreFiveProjectionLinearCovarianceMatrix,
    exactScoreFiveProjectionLinearCovectorFamily, Matrix.gram_apply,
    Matrix.smul_apply, smul_eq_mul]

/-- The exact-score linear covariance matrix is positive semidefinite. -/
theorem exactScoreFiveProjectionLinearCovarianceMatrix_posSemidef
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) :
    (exactScoreFiveProjectionLinearCovarianceMatrix e target v w).PosSemidef := by
  unfold exactScoreFiveProjectionLinearCovarianceMatrix
  exact (Matrix.posSemidef_gram ℝ
    (exactScoreFiveProjectionLinearCovectorFamily e target v w)).smul (by norm_num)

/-- A coordinate of the linear map in the exact-score decomposition is the
inner product with its named amplitude covector. -/
@[simp]
theorem exactScoreFiveProjectionLinearMap_apply_coordinate
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) (x : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    exactScoreFiveProjectionLinearMap e target v w x j =
      inner ℝ (exactScoreProjectedLinearCovector e target v (w j)) x := by
  simp [exactScoreFiveProjectionLinearMap, ContinuousLinearMap.comp_apply,
    EuclideanSpace.equiv, innerSL_apply_apply, PiLp.toLp_apply]

/-- A coordinate function of the exact-score linear map on the initialization
probability space. -/
def exactScoreFiveProjectionLinearMapCoordinateFunction {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) (j : Fin 5) :
    (InitializationCoordinate n r → ℝ) → ℝ :=
  fun z ↦ exactScoreFiveProjectionLinearMap e target v w
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z) j

/-- The exact score's linear Gaussian coordinates have precisely the
covariance matrix displayed above. This is the covariance relevant to the
fifth-singular-value premise in the exact-score small-ball theorem. -/
theorem covariance_exactScoreFiveProjectionLinearMap_coordinates
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (w : Fin 5 → Fin r → ℝ) (i j : Fin 5) :
    ProbabilityTheory.covariance
      (exactScoreFiveProjectionLinearMapCoordinateFunction e target v w i)
      (exactScoreFiveProjectionLinearMapCoordinateFunction e target v w j)
      (initializationProbabilitySpace n r) =
      exactScoreFiveProjectionLinearCovarianceMatrix e target v w i j := by
  change ProbabilityTheory.covariance
      (fun z : InitializationCoordinate n r → ℝ =>
        exactScoreFiveProjectionLinearMap e target v w
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) i)
      (fun z : InitializationCoordinate n r → ℝ =>
        exactScoreFiveProjectionLinearMap e target v w
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) j)
      (initializationProbabilitySpace n r) = _
  simpa only [exactScoreFiveProjectionLinearMapCoordinateFunction,
    exactScoreFiveProjectionLinearMap_apply_coordinate,
    exactScoreFiveProjectionLinearCovarianceMatrix_apply,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
    (covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn
      (ContinuousLinearMap.id ℝ (InitialAmplitudeEuclideanSpace n))
      (exactScoreProjectedLinearCovector e target v (w i))
      (exactScoreProjectedLinearCovector e target v (w j)))

#print axioms exactScoreFiveProjectionLinearCovarianceMatrix_posSemidef
#print axioms covariance_exactScoreFiveProjectionLinearMap_coordinates

end

end MMNNTrain
