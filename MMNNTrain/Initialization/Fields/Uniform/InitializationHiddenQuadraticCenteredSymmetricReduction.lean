import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticOffDiagonalFrobeniusEnvelope
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
The literal quadratic score depends only on the symmetric part of its
coefficient matrix.  This is the algebraic reduction required before a
signed-eigenvalue centered Gaussian quadratic concentration argument.
-/

namespace MMNNTrain

noncomputable section

/-- Symmetric part of a real quadratic coefficient matrix. -/
def sourceInitialHiddenQuadraticSymmetricPart
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (C + C.transpose)

/-- Transposition leaves a real Euclidean quadratic form unchanged. -/
theorem sourceInitialHiddenQuadraticMatrixForm_transpose
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm C.transpose xi =
      sourceInitialHiddenQuadraticMatrixForm C xi := by
  unfold sourceInitialHiddenQuadraticMatrixForm
  rw [show C.transpose.toEuclideanLin = C.toEuclideanLin.adjoint by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint C]
  rw [real_inner_comm]
  exact C.toEuclideanLin.adjoint_inner_left xi xi

/-- The skew-symmetric part of the literal coefficient matrix makes no
contribution to the quadratic remainder. -/
theorem sourceInitialHiddenQuadraticMatrixForm_symmetricPart
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm
      (sourceInitialHiddenQuadraticSymmetricPart C) xi =
      sourceInitialHiddenQuadraticMatrixForm C xi := by
  rw [sourceInitialHiddenQuadraticSymmetricPart,
    sourceInitialHiddenQuadraticMatrixForm_smul,
    sourceInitialHiddenQuadraticMatrixForm_add,
    sourceInitialHiddenQuadraticMatrixForm_transpose]
  ring

/-- Each of the five literal score remainders can be written using the
symmetric part, with the exact initialized amplitude normalization intact. -/
theorem sourceInitialHiddenKickQuadraticLiteralRemainder_apply_eq_symmetricForm
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ)
    (a : Fin 5 → Fin r) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j =
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
        sourceInitialHiddenQuadraticMatrixForm
          (sourceInitialHiddenQuadraticSymmetricPart
            (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j)) xi := by
  rw [sourceInitialHiddenKickQuadraticLiteralRemainder_apply_eq_quadraticForm]
  exact congrArg ((Real.sqrt (n : ℝ))⁻¹ ^ 2 * ·)
    (sourceInitialHiddenQuadraticMatrixForm_symmetricPart
      (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j) xi).symm

/-- Algebraically centered signed quadratic form.  Its Gaussian expectation
is zero, but this file does not yet prove its Laplace transform. -/
def sourceInitialHiddenQuadraticCenteredSymmetricForm
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  sourceInitialHiddenQuadraticMatrixForm
    (sourceInitialHiddenQuadraticSymmetricPart C) xi -
    (1 / 3 : ℝ) * (sourceInitialHiddenQuadraticSymmetricPart C).trace

/-- The literal coordinate is its centered signed quadratic form plus an
explicit trace shift.  A tail for the centered form alone is insufficient
when this deterministic shift is not small. -/
theorem sourceInitialHiddenKickQuadraticLiteralRemainder_apply_eq_centeredForm_add_trace
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ)
    (a : Fin 5 → Fin r) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j =
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
        (sourceInitialHiddenQuadraticCenteredSymmetricForm
          (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j) xi +
          (1 / 3 : ℝ) *
            (sourceInitialHiddenQuadraticSymmetricPart
              (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j)).trace) := by
  rw [sourceInitialHiddenKickQuadraticLiteralRemainder_apply_eq_symmetricForm]
  unfold sourceInitialHiddenQuadraticCenteredSymmetricForm
  ring

end

end MMNNTrain
