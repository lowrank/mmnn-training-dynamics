import MMNNTrain.InitializationCompressedSourceGramMeasurability
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
The measurable finite ridge resolvent for the fixed shifted-Legendre analysis
Gram.  This avoids a discontinuous hard spectral-projector selection.  The
analysis Gram is not identified here with the manuscript's Hilbert
compression Gram, and no covariance concentration or parametrix estimate is
asserted.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The finite analysis Gram with a scalar ridge. -/
def sourceShiftedLegendreAnalysisGramRidge {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) (mu : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sourceShiftedLegendreAnalysisGram (M := M) e + mu • 1

/-- The analysis Gram is exactly `Cᵀ C` for its finite fixed-test analysis
matrix. -/
theorem sourceShiftedLegendreAnalysisGram_eq_transpose_mul
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    sourceShiftedLegendreAnalysisGram (M := M) e =
      (Matrix.transpose
        (show Matrix (Option (Fin r) × Fin (M + 1)) (Fin n) ℝ from
          sourceShiftedLegendreAnalysisMatrix (M := M) e)) *
        (show Matrix (Option (Fin r) × Fin (M + 1)) (Fin n) ℝ from
          sourceShiftedLegendreAnalysisMatrix (M := M) e) := by
  ext k l
  rfl

/-- The finite fixed-test analysis Gram is positive semidefinite. -/
theorem sourceShiftedLegendreAnalysisGram_posSemidef {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    Matrix.PosSemidef (sourceShiftedLegendreAnalysisGram (M := M) e) := by
  rw [sourceShiftedLegendreAnalysisGram_eq_transpose_mul]
  let C : Matrix (Option (Fin r) × Fin (M + 1)) (Fin n) ℝ :=
    sourceShiftedLegendreAnalysisMatrix (M := M) e
  change Matrix.PosSemidef (Matrix.transpose C * C)
  have hconj : Matrix.conjTranspose C = Matrix.transpose C := by
    ext i j
    simp
  rw [← hconj]
  exact Matrix.posSemidef_conjTranspose_mul_self C

/-- A positive ridge makes the finite analysis Gram positive definite. -/
theorem sourceShiftedLegendreAnalysisGramRidge_posDef {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) {mu : ℝ} (hmu : 0 < mu) :
    Matrix.PosDef (sourceShiftedLegendreAnalysisGramRidge (M := M) e mu) := by
  unfold sourceShiftedLegendreAnalysisGramRidge
  exact Matrix.PosDef.posSemidef_add
    (sourceShiftedLegendreAnalysisGram_posSemidef (M := M) e)
    (Matrix.PosDef.one.smul hmu)

/-- A positive ridge has nonzero determinant, hence its total matrix inverse
is a genuine two-sided inverse. -/
theorem isUnit_det_sourceShiftedLegendreAnalysisGramRidge {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (sourceShiftedLegendreAnalysisGramRidge (M := M) e mu).det :=
  (isUnit_iff_ne_zero).mpr <|
    ne_of_gt (Matrix.PosDef.det_pos
      (sourceShiftedLegendreAnalysisGramRidge_posDef (M := M) e hmu))

private theorem measurable_matrix_inv {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) := by
  rw [show (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) =
      fun A => Ring.inverse A.det • A.adjugate by
        funext A
        exact Matrix.inv_def A]
  simp only [Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul
    continuous_id.matrix_adjugate.measurable

/-- The ridge matrix is measurable in the complementary environment. -/
theorem measurable_sourceShiftedLegendreAnalysisGramRidge_asFunction
    {n r M : ℕ} (mu : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      sourceShiftedLegendreAnalysisGramRidge (M := M) e mu) := by
  unfold sourceShiftedLegendreAnalysisGramRidge
  exact (measurable_sourceShiftedLegendreAnalysisGram_asFunction (n := n) (r := r)
    (M := M)).add measurable_const

/-- The finite regularized inverse acts jointly measurably on the
complementary environment and a raw amplitude vector. -/
def sourceShiftedLegendreAnalysisGramRidgeApply {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) (mu : ℝ) (xi : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ l,
    (sourceShiftedLegendreAnalysisGramRidge (M := M) e mu)⁻¹ k l * xi l

/-- The positive-ridge action solves the corresponding finite linear system
exactly. -/
theorem sourceShiftedLegendreAnalysisGramRidge_mulVec_apply {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) {mu : ℝ} (hmu : 0 < mu)
    (xi : Fin n → ℝ) :
    (sourceShiftedLegendreAnalysisGramRidge (M := M) e mu).mulVec
      (sourceShiftedLegendreAnalysisGramRidgeApply (M := M) e mu xi) = xi := by
  change (sourceShiftedLegendreAnalysisGramRidge (M := M) e mu).mulVec
    (((sourceShiftedLegendreAnalysisGramRidge (M := M) e mu)⁻¹).mulVec xi) = xi
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _
      (isUnit_det_sourceShiftedLegendreAnalysisGramRidge (M := M) e hmu),
    Matrix.one_mulVec]

theorem measurable_uncurry_sourceShiftedLegendreAnalysisGramRidgeApply
    {n r M : ℕ} (mu : ℝ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × (Fin n → ℝ) =>
      sourceShiftedLegendreAnalysisGramRidgeApply (M := M) ex.1 mu ex.2) := by
  unfold sourceShiftedLegendreAnalysisGramRidgeApply
  refine measurable_pi_lambda _ ?_
  intro k
  apply Finset.measurable_sum
  intro l hl
  exact
    (((measurable_matrix_inv (m := Fin n)).comp
      ((measurable_sourceShiftedLegendreAnalysisGramRidge_asFunction
        (n := n) (r := r) (M := M) mu).comp measurable_fst)).eval_matrix
      (i := k) (j := l)).mul
      ((measurable_pi_apply l).comp measurable_snd)

end

end MMNNTrain
