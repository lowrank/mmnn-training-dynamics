import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
Finite orthogonal-coordinate identities for a projection onto a supplied
orthonormal basis.  They isolate the algebraic `Cᵀ D C` step needed after an
application-specific orthogonality and normalization theorem has been proved.
-/

namespace MMNNTrain

noncomputable section

/-- Coordinates of ambient columns against an orthonormal basis of a
subspace. -/
def finiteOrthogonalCoordinateMatrix
    {ι κ E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) (b : OrthonormalBasis ι ℝ U) (columns : κ → E) :
    Matrix ι κ ℝ :=
  fun i k => inner ℝ (b i : E) (columns k)

/-- Orthogonal projection reconstructs from the supplied finite orthonormal
coordinates. -/
theorem orthogonalProjectionOnto_apply_eq_finiteOrthogonalCoordinate_sum
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℝ U) (x : E) :
    (U.orthogonalProjectionOnto x : E) =
      ∑ i, inner ℝ (b i : E) x • (b i : E) := by
  rw [b.orthogonalProjectionOnto_apply_eq_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul]

/-- The Gram matrix of finitely many projected columns is the transpose
times itself of their orthonormal coordinate matrix. -/
theorem gram_orthogonalProjectionOnto_eq_transpose_mul_finiteOrthogonalCoordinateMatrix
    {ι κ E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℝ U) (columns : κ → E) :
    Matrix.gram ℝ (fun k => U.orthogonalProjectionOnto (columns k)) =
      (finiteOrthogonalCoordinateMatrix U b columns).transpose *
        finiteOrthogonalCoordinateMatrix U b columns := by
  let projected : κ → U := fun k => U.orthogonalProjectionOnto (columns k)
  let C : Matrix ι κ ℝ := finiteOrthogonalCoordinateMatrix U b columns
  let A : Matrix ι κ ℝ := fun i k => b.repr (projected k) i
  have hcoordinate : A = C := by
    ext i k
    simpa only [projected, C, A, finiteOrthogonalCoordinateMatrix,
      b.repr_apply_apply] using
      (U.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (columns k))
  calc
    Matrix.gram ℝ (fun k => U.orthogonalProjectionOnto (columns k)) =
        Matrix.gram ℝ projected := rfl
    _ = (Matrix.conjTranspose A) * A :=
      Matrix.gram_eq_conjTranspose_mul b projected
    _ = C.transpose * C := by
      rw [hcoordinate]
      have hreal : C.transpose.map star = C.transpose := by
        ext i k
        simp
      simp only [Matrix.conjTranspose, hreal]
    _ = (finiteOrthogonalCoordinateMatrix U b columns).transpose *
        finiteOrthogonalCoordinateMatrix U b columns := rfl

/-- Scaling every coordinate row by a weight converts its unweighted Gram
to the diagonal weighted form `Cᵀ diag(w²) C`. -/
theorem transpose_weightedCoordinateMatrix_mul_eq_transpose_mul_diagonal_mul
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (weights : ι → ℝ) (C : Matrix ι κ ℝ) :
    (Matrix.transpose (show Matrix ι κ ℝ from fun i k => weights i * C i k)) *
        (show Matrix ι κ ℝ from fun i k => weights i * C i k) =
      (Matrix.transpose C * Matrix.diagonal fun i => weights i ^ 2) * C := by
  ext k l
  change (∑ i, (weights i * C i k) * (weights i * C i l)) =
    ∑ i, ((Matrix.transpose C * Matrix.diagonal fun i => weights i ^ 2) k i) * C i l
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Once an application identifies each orthonormal coordinate as a weighted
raw coefficient, its actual projection Gram is the corresponding `Cᵀ D C`
matrix.  This theorem assumes that identification and does not establish it. -/
theorem gram_orthogonalProjectionOnto_eq_weightedCoordinateGram
    {ι κ E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℝ U) (columns : κ → E)
    (weights : ι → ℝ) (rawCoordinates : Matrix ι κ ℝ)
    (hcoordinates : ∀ i k,
      finiteOrthogonalCoordinateMatrix U b columns i k = weights i * rawCoordinates i k) :
    Matrix.gram ℝ (fun k => U.orthogonalProjectionOnto (columns k)) =
      (Matrix.transpose rawCoordinates * Matrix.diagonal fun i => weights i ^ 2) *
        rawCoordinates := by
  rw [gram_orthogonalProjectionOnto_eq_transpose_mul_finiteOrthogonalCoordinateMatrix U b columns]
  have hmatrix : finiteOrthogonalCoordinateMatrix U b columns =
      fun i k => weights i * rawCoordinates i k := by
    ext i k
    exact hcoordinates i k
  rw [hmatrix, transpose_weightedCoordinateMatrix_mul_eq_transpose_mul_diagonal_mul]

end

end MMNNTrain
