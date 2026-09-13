import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Instances.Matrix

/-!
Finite measurable Gram projectors.  On a full-column-rank stratum the total
inverse below is the genuine Gram inverse; the rank-stratified phase selector
will supply that hypothesis.
-/

namespace MMNNTrain

noncomputable section

/-- Finite real matrix inversion is measurable, including singular matrices
where Lean's total inverse is zero. -/
theorem measurable_matrix_inv {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) := by
  rw [show (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) =
      fun A => Ring.inverse A.det • A.adjugate by
        funext A
        exact Matrix.inv_def A]
  simp only [Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul
    continuous_id.matrix_adjugate.measurable

/-- Matrix multiplication preserves measurability for finite real matrices. -/
theorem Measurable.matrix_mul {E m n p : Type*} [MeasurableSpace E]
    [Fintype n] (A : E → Matrix m n ℝ) (B : E → Matrix n p ℝ)
    (hA : Measurable A) (hB : Measurable B) :
    Measurable fun e => A e * B e := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  apply Finset.measurable_sum
  intro k _
  exact (hA.eval_matrix (i := i) (j := k)).mul (hB.eval_matrix (i := k) (j := j))

/-- Matrix transpose preserves measurability for finite real matrices. -/
theorem Measurable.matrix_transpose {E m n : Type*} [MeasurableSpace E]
    (A : E → Matrix m n ℝ) (hA : Measurable A) :
    Measurable fun e => (A e).transpose := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  exact hA.eval_matrix (i := j) (j := i)

/-- The coordinate projector formula for a full-column-rank matrix.  It is
defined at every matrix, but is an orthogonal projector only on the intended
nonzero-Gram-determinant stratum. -/
def matrixGramProjector (r q : ℕ) (B : Matrix (Fin r) (Fin q) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  B * (B.transpose * B)⁻¹ * B.transpose

/-- The Gram-projector formula is measurable in a measurable finite matrix. -/
theorem measurable_matrixGramProjector {E : Type*} [MeasurableSpace E] (r q : ℕ)
    (B : E → Matrix (Fin r) (Fin q) ℝ) (hB : Measurable B) :
    Measurable fun e => matrixGramProjector r q (B e) := by
  unfold matrixGramProjector
  have hBT : Measurable fun e => (B e).transpose := Measurable.matrix_transpose B hB
  have hGram : Measurable fun e => (B e).transpose * B e :=
    Measurable.matrix_mul _ _ hBT hB
  have hInv : Measurable fun e => ((B e).transpose * B e)⁻¹ :=
    measurable_matrix_inv.comp hGram
  have hLeft : Measurable fun e => B e * ((B e).transpose * B e)⁻¹ :=
    Measurable.matrix_mul _ _ hB hInv
  exact Measurable.matrix_mul _ _ hLeft hBT

/-- The full-column-rank stratum of a measurable matrix field, expressed by
the nonvanishing Gram determinant. -/
def matrixGramNonsingularSet {E : Type*} (r q : ℕ)
    (B : E → Matrix (Fin r) (Fin q) ℝ) : Set E :=
  {e | ((B e).transpose * B e).det ≠ 0}

/-- Every finite Gram nondegeneracy stratum is measurable. -/
theorem measurableSet_matrixGramNonsingularSet {E : Type*} [MeasurableSpace E]
    (r q : ℕ) (B : E → Matrix (Fin r) (Fin q) ℝ) (hB : Measurable B) :
    MeasurableSet (matrixGramNonsingularSet r q B) := by
  have hBT : Measurable fun e => (B e).transpose := Measurable.matrix_transpose B hB
  have hGram : Measurable fun e => (B e).transpose * B e :=
    Measurable.matrix_mul _ _ hBT hB
  let D : E → ℝ := fun e => ((B e).transpose * B e).det
  have hDet : Measurable D :=
    continuous_id.matrix_det.measurable.comp hGram
  change MeasurableSet (D ⁻¹' ({0} : Set ℝ)ᶜ)
  exact hDet (measurableSet_singleton (0 : ℝ)).compl

end

end MMNNTrain
