import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreHilbertOrthonormalBasis
import MMNNTrain.Scaffold.LinearAlgebra.FiniteMatrixGramSelector
import Mathlib.Analysis.Matrix.Order

/-!
A measurable continuous cutoff for the actual finite Hilbert-compression Gram.

The existing hard high/small/null projections are defined from eigenspaces and
are therefore not visibly measurable in the frozen initialization environment.
For a real symmetric finite matrix `G`, however, the positive part of
`G - a I` is the continuous hinge `(G - a I + |G - a I|) / 2`.  Mathlib's
continuous functional calculus makes the absolute-value map continuous for
finite matrices with the operator norm; that topology agrees with the usual
finite matrix topology.  Combining this hinge with the already constructed
finite Gram selector gives a measurable *orthogonal* range projector.

The economical route uses the cutoff range at `τ²` as a *strict* high space
and retains the equality eigenspace in its complement.  This avoids a random
spectral-gap event.  The file proves the resulting deterministic high and
complement compression inequalities, but does not yet build the conditional
Gaussian split or any probabilistic tail.
-/

namespace MMNNTrain

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- Shift the actual Euclidean-coordinate Gram by a deterministic scalar
threshold. -/
noncomputable def sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e - a • 1

/-- The shifted actual coordinate Gram remains Hermitian. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift_isHermitian
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    Matrix.IsHermitian
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a) := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
  exact (sourceShiftedLegendreHilbertOrthonormalCoordinateGram_posSemidef
    (M := M) e).isHermitian.sub
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all a))

/-- The shifted coordinate Gram is measurable in the non-amplitude
environment. -/
theorem measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
    {n r M : ℕ} (a : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a) := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
  exact (measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateGram
    (n := n) (r := r) (M := M)).sub measurable_const

/-- The continuous positive-part cutoff of the actual coordinate Gram at
`a`.  It is written through the matrix absolute value so its measurability is
obtained from global continuity, rather than from a measurable eigenbasis.

For a Hermitian shift `H`, Mathlib's `CFC.abs_add_self` identifies this with
the positive part `H⁺`, equivalently the functional-calculus hinge
`max (x - a) 0` applied to the Gram. -/
noncomputable def sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) •
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a +
      CFC.abs
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a))

/-- The explicit continuous formula is exactly the positive part of the
Hermitian shift.  Consequently it is the functional-calculus hinge, rather
than a soft or approximate replacement for that hinge. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_eq_posPart
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a =
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a)⁺ := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
  rw [add_comm
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a)
    (CFC.abs (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a)),
    CFC.abs_add_self
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a)
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift_isHermitian (M := M) e a)]
  module

/-- The actual continuous cutoff is positive semidefinite. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_posSemidef
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    Matrix.PosSemidef
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a) := by
  rw [sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_eq_posPart]
  exact Matrix.nonneg_iff_posSemidef.mp <|
    CFC.posPart_nonneg (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a)

/-- The Hermitian shift is bounded above in Loewner order by its continuous
positive cutoff.  On the kernel of the cutoff, this will give the weak
contractive-side threshold estimate. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift_le_positiveCutoff
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a ≤
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a := by
  rw [sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_eq_posPart]
  exact CFC.le_posPart
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift_isHermitian (M := M) e a)

/-- The shifted Gram times its positive cutoff is the cutoff square.  This
is the algebraic core of the later high-side quadratic lower bound: on the
cutoff range, the shifted form is nonnegative without any eigenvalue-gap
assumption. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift_mul_positiveCutoff_eq_sq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a *
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a =
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a *
        sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a := by
  rw [sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_eq_posPart]
  nth_rw 1 [← CFC.posPart_sub_negPart
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a)
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift_isHermitian (M := M) e a)]
  simp only [sub_mul, CFC.negPart_mul_posPart, sub_zero]

/-- The continuous cutoff is a positive Euclidean linear operator. -/
theorem sourceHilbertCoordinateGramPositiveCutoff_toEuclideanLin_isPositive
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e a).toEuclideanLin.IsPositive :=
  Matrix.isPositive_toEuclideanLin_iff.mpr
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_posSemidef
      (M := M) e a)

/-- In Euclidean coordinates, the shifted Gram followed by the cutoff is
the cutoff square. -/
theorem sourceHilbertCoordinateGramShift_toEuclideanLin_compPositiveCutoff_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a).toEuclideanLin ∘ₗ
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e a).toEuclideanLin =
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
        (M := M) e a).toEuclideanLin ∘ₗ
          (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
            (M := M) e a).toEuclideanLin := by
  simpa only [Matrix.toLpLin_mul_same] using
    congrArg (Matrix.toEuclideanLin (m := Fin n) (n := Fin n) (𝕜 := ℝ))
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift_mul_positiveCutoff_eq_sq
        (M := M) e a)

/-- The positive-cutoff-minus-shift linear operator is positive.  This is
the order statement that controls the strict-high complement once it is
shown to lie in the cutoff kernel. -/
theorem sourceHilbertCoordinateGramPositiveCutoff_subShift_toEuclideanLin_isPositive
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    LinearMap.IsPositive
      ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a -
        sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a).toEuclideanLin) :=
  Matrix.isPositive_toEuclideanLin_iff.mpr <|
    Matrix.le_iff.mp
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift_le_positiveCutoff
        (M := M) e a)

/-- Reassemble the genuine source Gram from its shifted coordinate matrix. -/
theorem sourceHilbertCoordinateGram_apply_eq_shift_add
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    sourceShiftedLegendreL2HilbertEuclideanGram e M x =
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
        (M := M) e a).toEuclideanLin x + a • x := by
  have hmatrix :
      sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e =
        sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a +
          a • 1 := by
    unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
    exact (sub_add_cancel
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e)
      (a • (1 : Matrix (Fin n) (Fin n) ℝ))).symm
  rw [sourceShiftedLegendreL2HilbertEuclideanGram_eq_coordinateGram_toEuclideanLin]
  have hlinear := congrArg (Matrix.toEuclideanLin (m := Fin n) (n := Fin n) (𝕜 := ℝ)) hmatrix
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, one_smul] using
    congrArg (fun T : Module.End ℝ (InitialAmplitudeEuclideanSpace n) => T x) hlinear

/-- Every vector in the continuous-cutoff range satisfies the exact
shifted-Gram quadratic lower bound.  This is the strict-high-side estimate
before specializing the cutoff point to `τ²`. -/
theorem sourceHilbertCoordinateGram_quadratic_lower_onPositiveCutoffRange
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ)
    {x : InitialAmplitudeEuclideanSpace n}
    (hx : x ∈ LinearMap.range
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
        (M := M) e a).toEuclideanLin) :
    a * ‖x‖ ^ 2 ≤
      inner ℝ (sourceShiftedLegendreL2HilbertEuclideanGram e M x) x := by
  obtain ⟨y, hy⟩ := hx
  have hshift_cutoff :
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
        (M := M) e a).toEuclideanLin x =
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e a).toEuclideanLin x := by
    rw [← hy]
    simpa only [LinearMap.comp_apply] using
      congrArg (fun T : Module.End ℝ (InitialAmplitudeEuclideanSpace n) => T y)
        (sourceHilbertCoordinateGramShift_toEuclideanLin_compPositiveCutoff_eq
          (M := M) e a)
  have hpositive : 0 ≤ inner ℝ
      ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
        (M := M) e a).toEuclideanLin x) x := by
    simpa only [RCLike.re_to_real] using
      (sourceHilbertCoordinateGramPositiveCutoff_toEuclideanLin_isPositive
        (M := M) e a).re_inner_nonneg_left x
  rw [sourceHilbertCoordinateGram_apply_eq_shift_add e a x, hshift_cutoff, inner_add_left,
    real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  nlinarith

/-- Every vector orthogonal to the continuous-cutoff range has the weak
complementary compression bound.  The equality eigenspace at the cutoff is
therefore safely assigned to this side of the strict split. -/
theorem sq_norm_sourceCompression_le_onPositiveCutoffRange_orthogonal
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ)
    {x : InitialAmplitudeEuclideanSpace n}
    (hx : x ∈ (LinearMap.range
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
        (M := M) e a).toEuclideanLin)ᗮ) :
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M x‖ ^ 2 ≤
      a * ‖x‖ ^ 2 := by
  have hcutoff_symmetric :=
    (sourceHilbertCoordinateGramPositiveCutoff_toEuclideanLin_isPositive
      (M := M) e a).isSymmetric
  have hcutoff_zero :
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
        (M := M) e a).toEuclideanLin x = 0 := by
    have hker : x ∈ LinearMap.ker
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e a).toEuclideanLin := by
      rw [← hcutoff_symmetric.orthogonal_range]
      exact hx
    exact hker
  have hresidual : 0 ≤ inner ℝ
      ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a -
        sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
          (M := M) e a).toEuclideanLin x) x := by
    simpa only [RCLike.re_to_real] using
      (sourceHilbertCoordinateGramPositiveCutoff_subShift_toEuclideanLin_isPositive
        (M := M) e a).re_inner_nonneg_left x
  have hshift_nonpos : inner ℝ
      ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
        (M := M) e a).toEuclideanLin x) x ≤ 0 := by
    have hnonneg : 0 ≤ -inner ℝ
        ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
          (M := M) e a).toEuclideanLin x) x := by
      simpa [map_sub, hcutoff_zero] using hresidual
    linarith
  rw [← inner_sourceShiftedLegendreL2HilbertEuclideanGram_self,
    sourceHilbertCoordinateGram_apply_eq_shift_add e a x, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith

/-- The actual continuous cutoff is measurable.  This is the key advantage
over the hard threshold projector: no random eigenspace or eigenvector is
selected here. -/
theorem measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
    {n r M : ℕ} (a : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a) := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
  let H : NonAmplitudeEnvironment n r → Matrix (Fin n) (Fin n) ℝ :=
    fun e ↦ sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift (M := M) e a
  have hH : Measurable H :=
    measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
      (n := n) (r := r) (M := M) a
  exact
    (measurable_const : Measurable (fun _ : NonAmplitudeEnvironment n r ↦ (1 / 2 : ℝ))).smul
      (hH.add (CFC.continuous_abs.measurable.comp hH))

/-- A measurable matrix representative of the orthogonal projector onto the
range of the continuous cutoff.  The finite Gram selector works at every
rank, so no nonzero-minor case split is exposed to later probabilistic code. -/
noncomputable def
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  finiteMatrixGramProjector n n
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a)

/-- The continuous-cutoff range projector is measurable in the frozen
environment. -/
theorem
    measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
    {n r M : ℕ} (a : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) e a) := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
  exact (measurable_finiteMatrixGramProjector n n).comp
    (measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (n := n) (r := r) (M := M) a)

/-- The measurable cutoff projector is exactly the Euclidean orthogonal
projection onto the cutoff's column range. -/
theorem
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjection_toEuclideanLin_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e a).toEuclideanLin =
      (LinearMap.range
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e a).toEuclideanLin).starProjection := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
  exact finiteMatrixGramProjector_toEuclideanLin_eq_starProjection n n _

/-- The measurable strict-high projector used by the economical replacement
for the manuscript's non-strict spectral split.  Its cutoff is at `τ²`, so
the equality eigenspace is intentionally retained by the complementary
contractive component rather than requiring a random spectral-gap event. -/
noncomputable def sourceActualCompressionStrictHighProjectionMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
    (M := M) e (tau ^ 2)

/-- The strict-high measurable projector is measurable in the frozen
environment. -/
theorem measurable_sourceActualCompressionStrictHighProjectionMatrix
    {n r M : ℕ} (tau : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau) :=
  measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
    (n := n) (r := r) (M := M) (tau ^ 2)

/-- The strict-high matrix is the Euclidean orthogonal projector onto the
range of the exact continuous hinge at `τ²`. -/
theorem sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin =
      (LinearMap.range
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e (tau ^ 2)).toEuclideanLin).starProjection :=
  sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjection_toEuclideanLin_eq
    (M := M) e (tau ^ 2)

/-- The strict-high projector has exactly the continuous-cutoff range. -/
theorem range_sourceActualCompressionStrictHighProjectionMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    LinearMap.range
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin =
      LinearMap.range
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e (tau ^ 2)).toEuclideanLin := by
  let _ : CompleteSpace (LinearMap.range
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
        (M := M) e (tau ^ 2)).toEuclideanLin) :=
    FiniteDimensional.complete ℝ _
  rw [sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq]
  exact Submodule.range_starProjection _

/-- The genuine Hilbert compression has the threshold lower bound on the
measurable strict-high projection. -/
theorem sq_norm_sourceCompression_strictHighProjection_lower
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    tau ^ 2 * ‖(sourceActualCompressionStrictHighProjectionMatrix
      (M := M) e tau).toEuclideanLin x‖ ^ 2 ≤
      ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
        ((sourceActualCompressionStrictHighProjectionMatrix
          (M := M) e tau).toEuclideanLin x)‖ ^ 2 := by
  rw [← inner_sourceShiftedLegendreL2HilbertEuclideanGram_self]
  apply sourceHilbertCoordinateGram_quadratic_lower_onPositiveCutoffRange e (tau ^ 2)
  rw [← range_sourceActualCompressionStrictHighProjectionMatrix]
  exact ⟨x, rfl⟩

/-- The measurable complement of the strict-high cutoff projector.  It is
the component on which the later deterministic compression estimate must be
proved with the weak threshold bound `≤ τ`. -/
noncomputable def sourceActualCompressionStrictHighComplementMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau

/-- The strict-high complementary matrix is measurable in the frozen
environment. -/
theorem measurable_sourceActualCompressionStrictHighComplementMatrix
    {n r M : ℕ} (tau : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceActualCompressionStrictHighComplementMatrix (M := M) e tau) := by
  unfold sourceActualCompressionStrictHighComplementMatrix
  exact measurable_const.sub
    (measurable_sourceActualCompressionStrictHighProjectionMatrix
      (n := n) (r := r) (M := M) tau)

/-- The complementary matrix is the orthogonal complement projector of the
continuous strict-high cutoff range. -/
theorem sourceActualCompressionStrictHighComplementMatrix_toEuclideanLin_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin =
      LinearMap.id -
        (LinearMap.range
          (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
            (M := M) e (tau ^ 2)).toEuclideanLin).starProjection.toLinearMap := by
  rw [sourceActualCompressionStrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq]

/-- The strict-high and complementary matrix images sum to the original
amplitude vector. -/
theorem sourceActualCompressionStrictHighProjection_add_complement_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x +
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin x = x := by
  rw [sourceActualCompressionStrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-- The strict-high and complementary images are orthogonal. -/
theorem inner_sourceActualCompressionStrictHighProjection_complement_apply_eq_zero
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    (x y : InitialAmplitudeEuclideanSpace n) :
    inner ℝ ((sourceActualCompressionStrictHighProjectionMatrix
      (M := M) e tau).toEuclideanLin x)
      ((sourceActualCompressionStrictHighComplementMatrix
        (M := M) e tau).toEuclideanLin y) = 0 := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hhigh : (sourceActualCompressionStrictHighProjectionMatrix
      (M := M) e tau).toEuclideanLin x ∈ K := by
    rw [sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq]
    exact Submodule.starProjection_apply_mem _ _
  have hcomplement : (sourceActualCompressionStrictHighComplementMatrix
      (M := M) e tau).toEuclideanLin y ∈ Kᗮ := by
    rw [sourceActualCompressionStrictHighComplementMatrix_toEuclideanLin_eq]
    exact Submodule.sub_starProjection_mem_orthogonal y
  exact Submodule.inner_right_of_mem_orthogonal hhigh hcomplement

/-- The genuine Hilbert compression has the weak threshold upper bound on
the measurable strict-high complement.  This is deliberately weak at the
cutoff: directions with eigenvalue exactly `τ²` belong to this complement. -/
theorem sq_norm_sourceCompression_strictHighComplement_upper
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
        ((sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin x)‖ ^ 2 ≤
      tau ^ 2 * ‖(sourceActualCompressionStrictHighComplementMatrix
        (M := M) e tau).toEuclideanLin x‖ ^ 2 := by
  apply sq_norm_sourceCompression_le_onPositiveCutoffRange_orthogonal e (tau ^ 2)
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hprojection :
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin =
        K.starProjection := by
    simpa only [K] using
      (sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq (M := M) e tau)
  change (sourceActualCompressionStrictHighComplementMatrix
    (M := M) e tau).toEuclideanLin x ∈ Kᗮ
  rw [sourceActualCompressionStrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.id_apply, hprojection]
  change x - K.starProjection x ∈ Kᗮ
  exact Submodule.sub_starProjection_mem_orthogonal (K := K) x

/-- The norm form of the strict-high lower bound. -/
theorem norm_sourceCompression_strictHighProjection_lower
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    tau * ‖(sourceActualCompressionStrictHighProjectionMatrix
      (M := M) e tau).toEuclideanLin x‖ ≤
      ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
        ((sourceActualCompressionStrictHighProjectionMatrix
          (M := M) e tau).toEuclideanLin x)‖ := by
  apply le_of_sq_le_sq
  · simpa only [mul_pow] using
      (sq_norm_sourceCompression_strictHighProjection_lower e tau x)
  · exact norm_nonneg _

/-- The strict-high complement is norm-contractive as an orthogonal
projection. -/
theorem norm_sourceActualCompressionStrictHighComplement_apply_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖(sourceActualCompressionStrictHighComplementMatrix
      (M := M) e tau).toEuclideanLin x‖ ≤ ‖x‖ := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hprojection :
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin =
        K.starProjection := by
    simpa only [K] using
      (sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq (M := M) e tau)
  rw [sourceActualCompressionStrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.id_apply, hprojection]
  change ‖x - K.starProjection x‖ ≤ ‖x‖
  simpa only [Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply] using Kᗮ.norm_starProjection_apply_le x

/-- The norm form of the weak complementary compression bound. -/
theorem norm_sourceCompression_strictHighComplement_apply_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) (htau : 0 ≤ tau)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
        ((sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin x)‖ ≤ tau * ‖x‖ := by
  have hcomponent :
      ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
          ((sourceActualCompressionStrictHighComplementMatrix
            (M := M) e tau).toEuclideanLin x)‖ ≤
        tau * ‖(sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin x‖ := by
    apply le_of_sq_le_sq
    · simpa only [mul_pow] using
        (sq_norm_sourceCompression_strictHighComplement_upper e tau x)
    · exact mul_nonneg htau (norm_nonneg _)
  calc
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
        ((sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin x)‖ ≤
        tau * ‖(sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin x‖ := hcomponent
    _ ≤ tau * ‖x‖ := by
      exact mul_le_mul_of_nonneg_left
        (norm_sourceActualCompressionStrictHighComplement_apply_le e tau x) htau

/-- A spectral separation condition sufficient for a later identification of
the cutoff range with the hard high-threshold spectral space.  The left
endpoint may be chosen strictly below the manuscript value `τ²`; then all
eigenvalues are either at most `a` or at least `b`.

The condition is deliberately recorded in the concrete finite coordinate
Gram, where the cutoff lives.  Proving its probability estimate and proving
the ensuing equality with `sourceHighSingularSubspace` are separate tasks. -/
def sourceShiftedLegendreHilbertOrthonormalCoordinateGramHasSpectralGap
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a b : ℝ) : Prop :=
  ∀ i,
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGram_posSemidef
      (M := M) e).isHermitian.eigenvalues i ≤ a ∨
    b ≤ (sourceShiftedLegendreHilbertOrthonormalCoordinateGram_posSemidef
      (M := M) e).isHermitian.eigenvalues i

end

end MMNNTrain
