import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10GramMeasurability
import MMNNTrain.Scaffold.LinearAlgebra.FiniteMatrixGramSelector
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
Measurable strict spectral cutoff for the direct-Taylor `H^10` Gram.

The direct-Taylor smooth-core Gram is now an actual measurable finite matrix.
This file applies the existing continuous-positive-part and finite-matrix
selector pattern to it.  The equality eigenspace stays on the complement
side, so no measurable eigenbasis or random spectral-gap event is needed.
-/

namespace MMNNTrain

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- Shift the direct-Taylor smooth-core Gram by a deterministic threshold. -/
noncomputable def sourceDirectTaylorH10GramShift {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M - a • 1

/-- The shifted direct-Taylor smooth-core Gram is Hermitian. -/
theorem sourceDirectTaylorH10GramShift_isHermitian {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    Matrix.IsHermitian (sourceDirectTaylorH10GramShift e M a) := by
  unfold sourceDirectTaylorH10GramShift
  exact (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix_posSemidef e M).isHermitian.sub
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all a))

/-- The shifted direct-Taylor smooth-core Gram is measurable in the frozen
non-amplitude environment. -/
theorem measurable_sourceDirectTaylorH10GramShift {n r : ℕ}
    (M : ℕ) (a : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦ sourceDirectTaylorH10GramShift e M a) := by
  unfold sourceDirectTaylorH10GramShift
  exact (measurable_sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix
    (n := n) (r := r) M).sub
    measurable_const

/-- The continuous positive-part cutoff of the direct-Taylor `H^10` Gram. -/
noncomputable def sourceDirectTaylorH10GramPositiveCutoff {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) •
    (sourceDirectTaylorH10GramShift e M a + CFC.abs (sourceDirectTaylorH10GramShift e M a))

/-- The explicit continuous cutoff is the positive part of the Hermitian
threshold shift. -/
theorem sourceDirectTaylorH10GramPositiveCutoff_eq_posPart {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    sourceDirectTaylorH10GramPositiveCutoff e M a =
      (sourceDirectTaylorH10GramShift e M a)⁺ := by
  unfold sourceDirectTaylorH10GramPositiveCutoff
  calc
    (1 / 2 : ℝ) •
        (sourceDirectTaylorH10GramShift e M a +
          CFC.abs (sourceDirectTaylorH10GramShift e M a)) =
        (1 / 2 : ℝ) •
          (CFC.abs (sourceDirectTaylorH10GramShift e M a) +
            sourceDirectTaylorH10GramShift e M a) := by rw [add_comm]
    _ = (sourceDirectTaylorH10GramShift e M a)⁺ := by
      rw [CFC.abs_add_self (sourceDirectTaylorH10GramShift e M a)
        (sourceDirectTaylorH10GramShift_isHermitian e M a)]
      module

/-- The continuous direct-Taylor `H^10` cutoff is positive semidefinite. -/
theorem sourceDirectTaylorH10GramPositiveCutoff_posSemidef {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    Matrix.PosSemidef (sourceDirectTaylorH10GramPositiveCutoff e M a) := by
  rw [sourceDirectTaylorH10GramPositiveCutoff_eq_posPart]
  exact Matrix.nonneg_iff_posSemidef.mp <|
    CFC.posPart_nonneg (sourceDirectTaylorH10GramShift e M a)

/-- The shifted direct-Taylor smooth-core Gram is bounded above by its
continuous positive cutoff. -/
theorem sourceDirectTaylorH10GramShift_le_positiveCutoff {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    sourceDirectTaylorH10GramShift e M a ≤ sourceDirectTaylorH10GramPositiveCutoff e M a := by
  rw [sourceDirectTaylorH10GramPositiveCutoff_eq_posPart]
  exact CFC.le_posPart (sourceDirectTaylorH10GramShift_isHermitian e M a)

/-- The shifted direct-Taylor smooth-core Gram acts as the identity on the
positive-cutoff range, up to the cutoff factor. -/
theorem sourceDirectTaylorH10GramShift_mul_positiveCutoff_eq_sq {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    sourceDirectTaylorH10GramShift e M a * sourceDirectTaylorH10GramPositiveCutoff e M a =
      sourceDirectTaylorH10GramPositiveCutoff e M a *
        sourceDirectTaylorH10GramPositiveCutoff e M a := by
  rw [sourceDirectTaylorH10GramPositiveCutoff_eq_posPart]
  nth_rw 1 [← CFC.posPart_sub_negPart (sourceDirectTaylorH10GramShift e M a)
      (sourceDirectTaylorH10GramShift_isHermitian e M a)]
  simp only [sub_mul, CFC.negPart_mul_posPart, sub_zero]

/-- The continuous direct-Taylor cutoff is positive as a Euclidean operator. -/
theorem sourceDirectTaylorH10GramPositiveCutoff_toEuclideanLin_isPositive {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin.IsPositive :=
  Matrix.isPositive_toEuclideanLin_iff.mpr
    (sourceDirectTaylorH10GramPositiveCutoff_posSemidef e M a)

/-- In Euclidean coordinates, shifted Gram followed by its cutoff equals the
cutoff square. -/
theorem sourceDirectTaylorH10GramShift_toEuclideanLin_compPositiveCutoff_eq {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    (sourceDirectTaylorH10GramShift e M a).toEuclideanLin ∘ₗ
        (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin =
      (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin ∘ₗ
        (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin := by
  simpa only [Matrix.toLpLin_mul_same] using
    congrArg (Matrix.toEuclideanLin (m := Fin n) (n := Fin n) (𝕜 := ℝ))
      (sourceDirectTaylorH10GramShift_mul_positiveCutoff_eq_sq e M a)

/-- The positive-cutoff-minus-shift Euclidean operator is positive. -/
theorem sourceDirectTaylorH10GramPositiveCutoff_subShift_toEuclideanLin_isPositive
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    ((sourceDirectTaylorH10GramPositiveCutoff e M a -
      sourceDirectTaylorH10GramShift e M a).toEuclideanLin).IsPositive :=
  Matrix.isPositive_toEuclideanLin_iff.mpr <|
    Matrix.le_iff.mp (sourceDirectTaylorH10GramShift_le_positiveCutoff e M a)

/-- Reassemble the exact smooth-core Gram from its shifted matrix form. -/
theorem sourceDirectTaylorH10Gram_apply_eq_shift_add {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M x =
      (sourceDirectTaylorH10GramShift e M a).toEuclideanLin x + a • x := by
  have hmatrix : sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M =
      sourceDirectTaylorH10GramShift e M a + a • 1 := by
    unfold sourceDirectTaylorH10GramShift
    exact (sub_add_cancel
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M)
      (a • (1 : Matrix (Fin n) (Fin n) ℝ))).symm
  rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_eq_matrix_toEuclideanLin]
  have hlinear := congrArg (Matrix.toEuclideanLin (m := Fin n) (n := Fin n) (𝕜 := ℝ)) hmatrix
  simpa only [map_add, map_smul, LinearMap.add_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    LinearMap.smul_apply, one_smul] using
    congrArg (fun T : Module.End ℝ (InitialAmplitudeEuclideanSpace n) ↦ T x) hlinear

/-- Every vector in the positive-cutoff range has the direct `H^10` Gram
quadratic lower bound at the selected threshold. -/
theorem sourceDirectTaylorH10Gram_quadratic_lower_onPositiveCutoffRange {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ)
    {x : InitialAmplitudeEuclideanSpace n}
    (hx : x ∈ LinearMap.range (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin) :
    a * ‖x‖ ^ 2 ≤ inner ℝ (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M x) x := by
  obtain ⟨y, hy⟩ := hx
  have hshift_cutoff : (sourceDirectTaylorH10GramShift e M a).toEuclideanLin x =
      (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin x := by
    rw [← hy]
    simpa only [LinearMap.comp_apply] using
      congrArg (fun T : Module.End ℝ (InitialAmplitudeEuclideanSpace n) ↦ T y)
        (sourceDirectTaylorH10GramShift_toEuclideanLin_compPositiveCutoff_eq e M a)
  have hpositive : 0 ≤ inner ℝ
      ((sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin x) x := by
    simpa using
      ((sourceDirectTaylorH10GramPositiveCutoff_toEuclideanLin_isPositive e M a).re_inner_nonneg_left x)
  rw [sourceDirectTaylorH10Gram_apply_eq_shift_add e M a x, hshift_cutoff,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith

/-- On the orthogonal complement of the cutoff range, the direct `H^10`
compression has the weak threshold upper bound. -/
theorem sq_norm_sourceDirectTaylorH10Compression_le_onPositiveCutoffRange_orthogonal
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ)
    {x : InitialAmplitudeEuclideanSpace n}
    (hx : x ∈ (LinearMap.range (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin)ᗮ) :
    ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M x‖ ^ 2 ≤
      a * ‖x‖ ^ 2 := by
  have hcutoff_symmetric :=
    (sourceDirectTaylorH10GramPositiveCutoff_toEuclideanLin_isPositive e M a).isSymmetric
  have hcutoff_zero : (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin x = 0 := by
    have hker : x ∈
        LinearMap.ker (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin := by
      rw [← hcutoff_symmetric.orthogonal_range]
      exact hx
    exact hker
  have hresidual : 0 ≤ inner ℝ
      ((sourceDirectTaylorH10GramPositiveCutoff e M a -
        sourceDirectTaylorH10GramShift e M a).toEuclideanLin x) x := by
    simpa using
      ((sourceDirectTaylorH10GramPositiveCutoff_subShift_toEuclideanLin_isPositive e M a).re_inner_nonneg_left x)
  have hshift_nonpos :
      inner ℝ ((sourceDirectTaylorH10GramShift e M a).toEuclideanLin x) x ≤ 0 := by
    have hnonneg :
        0 ≤ -inner ℝ ((sourceDirectTaylorH10GramShift e M a).toEuclideanLin x) x := by
      simpa [map_sub, hcutoff_zero] using hresidual
    linarith
  rw [← inner_sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_self,
    sourceDirectTaylorH10Gram_apply_eq_shift_add e M a x, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith

/-- The continuous direct-Taylor `H^10` cutoff is measurable without a
choice of eigenvectors. -/
theorem measurable_sourceDirectTaylorH10GramPositiveCutoff {n r : ℕ}
    (M : ℕ) (a : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceDirectTaylorH10GramPositiveCutoff e M a) := by
  unfold sourceDirectTaylorH10GramPositiveCutoff
  let H : NonAmplitudeEnvironment n r → Matrix (Fin n) (Fin n) ℝ :=
    fun e ↦ sourceDirectTaylorH10GramShift e M a
  have hH : Measurable H := measurable_sourceDirectTaylorH10GramShift M a
  exact
    (measurable_const : Measurable (fun _ : NonAmplitudeEnvironment n r ↦ (1 / 2 : ℝ))).smul
      (hH.add (CFC.continuous_abs.measurable.comp hH))

/-- A measurable matrix representative of the orthogonal projector onto the
range of the direct-Taylor smooth-core positive cutoff. -/
noncomputable def sourceDirectTaylorH10GramPositiveCutoffProjectionMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  finiteMatrixGramProjector n n (sourceDirectTaylorH10GramPositiveCutoff e M a)

/-- The direct-Taylor smooth-core cutoff projector is measurable. -/
theorem measurable_sourceDirectTaylorH10GramPositiveCutoffProjectionMatrix {n r : ℕ}
    (M : ℕ) (a : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceDirectTaylorH10GramPositiveCutoffProjectionMatrix e M a) := by
  unfold sourceDirectTaylorH10GramPositiveCutoffProjectionMatrix
  exact (measurable_finiteMatrixGramProjector n n).comp
    (measurable_sourceDirectTaylorH10GramPositiveCutoff M a)

/-- The selected cutoff matrix is exactly the Euclidean orthogonal projection
onto the continuous cutoff range. -/
theorem sourceDirectTaylorH10GramPositiveCutoffProjection_toEuclideanLin_eq
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : ℝ) :
    (sourceDirectTaylorH10GramPositiveCutoffProjectionMatrix e M a).toEuclideanLin =
      (LinearMap.range
        (sourceDirectTaylorH10GramPositiveCutoff e M a).toEuclideanLin).starProjection := by
  unfold sourceDirectTaylorH10GramPositiveCutoffProjectionMatrix
  exact finiteMatrixGramProjector_toEuclideanLin_eq_starProjection n n _

/-- The measurable strict-high projection for the direct-Taylor `H^10`
compression.  The threshold equality eigenspace remains in its complement. -/
noncomputable def sourceDirectTaylorH10StrictHighProjectionMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sourceDirectTaylorH10GramPositiveCutoffProjectionMatrix e M (tau ^ 2)

/-- The direct-Taylor `H^10` strict-high projection is measurable. -/
theorem measurable_sourceDirectTaylorH10StrictHighProjectionMatrix {n r : ℕ}
    (M : ℕ) (tau : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceDirectTaylorH10StrictHighProjectionMatrix e M tau) :=
  measurable_sourceDirectTaylorH10GramPositiveCutoffProjectionMatrix M (tau ^ 2)

/-- The strict-high direct-Taylor projection is the orthogonal projector onto
the positive-cutoff range at `tau^2`. -/
theorem sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin =
      (LinearMap.range
        (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin).starProjection :=
  sourceDirectTaylorH10GramPositiveCutoffProjection_toEuclideanLin_eq e M (tau ^ 2)

/-- The measurable complementary projection for the direct-Taylor `H^10`
strict-high split. -/
noncomputable def sourceDirectTaylorH10StrictHighComplementMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - sourceDirectTaylorH10StrictHighProjectionMatrix e M tau

/-- The direct-Taylor `H^10` strict-high complement is measurable. -/
theorem measurable_sourceDirectTaylorH10StrictHighComplementMatrix {n r : ℕ}
    (M : ℕ) (tau : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceDirectTaylorH10StrictHighComplementMatrix e M tau) := by
  unfold sourceDirectTaylorH10StrictHighComplementMatrix
  exact measurable_const.sub (measurable_sourceDirectTaylorH10StrictHighProjectionMatrix M tau)

/-- The two measurable direct-Taylor `H^10` split images sum to the original
Euclidean amplitude. -/
theorem sourceDirectTaylorH10StrictHighProjection_add_complement_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x +
      (sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x = x := by
  rw [sourceDirectTaylorH10StrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-- The direct-Taylor `H^10` high and complementary images are orthogonal. -/
theorem inner_sourceDirectTaylorH10StrictHighProjection_complement_apply_eq_zero
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (x y : InitialAmplitudeEuclideanSpace n) :
    inner ℝ ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x)
      ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin y) = 0 := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hhigh : (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x ∈ K := by
    rw [sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq]
    exact Submodule.starProjection_apply_mem _ _
  have hcomplement :
      (sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin y ∈ Kᗮ := by
    rw [sourceDirectTaylorH10StrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
      LinearMap.sub_apply, LinearMap.id_apply]
    have hprojection :
        (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin =
          K.starProjection := by
      simpa only [K] using
        (sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq e M tau)
    rw [hprojection]
    exact Submodule.sub_starProjection_mem_orthogonal (K := K) y
  exact Submodule.inner_right_of_mem_orthogonal hhigh hcomplement

/-- The strict-high direct-Taylor `H^10` projector has exactly the continuous
positive-cutoff range at `tau^2`. -/
theorem range_sourceDirectTaylorH10StrictHighProjectionMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    LinearMap.range (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin =
      LinearMap.range (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin := by
  let _ : CompleteSpace (LinearMap.range
      (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin) :=
    FiniteDimensional.complete ℝ _
  rw [sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq]
  exact Submodule.range_starProjection _

/-- The direct-Taylor smooth-core compression has the threshold lower bound
on the measurable strict-high image. -/
theorem sq_norm_sourceDirectTaylorH10Compression_strictHighProjection_lower
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    tau ^ 2 * ‖(sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x‖ ^ 2 ≤
      ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
        ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x)‖ ^ 2 := by
  rw [← inner_sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_self]
  apply sourceDirectTaylorH10Gram_quadratic_lower_onPositiveCutoffRange e M (tau ^ 2)
  rw [← range_sourceDirectTaylorH10StrictHighProjectionMatrix]
  exact ⟨x, rfl⟩

/-- The direct-Taylor compression energy on the strict-high projection is no
larger than its energy on the original amplitude. -/
theorem norm_sourceDirectTaylorH10Compression_strictHighProjection_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
        ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x)‖ ≤
      ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M x‖ := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hprojection :
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin =
        K.starProjection := by
    simpa only [K] using
      (sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq e M tau)
  have hgram_invariant : ∀ {u : InitialAmplitudeEuclideanSpace n}, u ∈ K →
      sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M u ∈ K := by
    intro u hu
    rcases hu with ⟨v, rfl⟩
    rw [sourceDirectTaylorH10Gram_apply_eq_shift_add e M (tau ^ 2)]
    refine ⟨(sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin v +
      (tau ^ 2) • v, ?_⟩
    have hcutoff := congrArg (fun T :
        Module.End ℝ (InitialAmplitudeEuclideanSpace n) ↦ T v)
      (sourceDirectTaylorH10GramShift_toEuclideanLin_compPositiveCutoff_eq e M (tau ^ 2))
    have hshift :
        (sourceDirectTaylorH10GramShift e M (tau ^ 2)).toEuclideanLin
            ((sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin v) =
          (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin
            ((sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin v) := by
      simpa only [LinearMap.comp_apply] using hcutoff
    rw [hshift, map_add, map_smul]

  let S := sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
  have hcross (u v : InitialAmplitudeEuclideanSpace n) :
      inner ℝ (S u) (S v) =
        inner ℝ (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M u) v := by
    let _ : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
      finiteDimensional_directTaylorH10HilbertSubspace r M
    change inner ℝ (S u) (S v) =
      inner ℝ ((sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint e M ∘ₗ
        S) u) v
    rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint]
    simp only [LinearMap.comp_apply]
    rw [LinearMap.adjoint_inner_left]

  have horth : inner ℝ
      (S (K.starProjection x)) (S (x - K.starProjection x)) = 0 := by
    rw [hcross]
    apply Submodule.inner_right_of_mem_orthogonal
      (hgram_invariant (Submodule.starProjection_apply_mem K x))
    exact Submodule.sub_starProjection_mem_orthogonal (K := K) x
  have hsplit : S x = S (K.starProjection x) + S (x - K.starProjection x) := by
    rw [← map_add]
    congr 1
    abel
  have hpyth : ‖S x‖ ^ 2 = ‖S (K.starProjection x)‖ ^ 2 +
      ‖S (x - K.starProjection x)‖ ^ 2 := by
    rw [hsplit]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hprojection]
  have henergy : ‖S (K.starProjection x)‖ ^ 2 ≤ ‖S x‖ ^ 2 := by
    rw [hpyth]
    nlinarith [sq_nonneg ‖S (x - K.starProjection x)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp henergy

/-- The complementary direct-Taylor `H^10` matrix is the orthogonal
complementary projection of the strict high range. -/
theorem sourceDirectTaylorH10StrictHighComplementMatrix_toEuclideanLin_eq
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ) :
    (sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin =
      LinearMap.id - ((LinearMap.range
        (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin).starProjection.toLinearMap) := by
  rw [sourceDirectTaylorH10StrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq]

/-- The native strict-high complement is norm-contractive, since it is the
orthogonal complementary projection of the positive-cutoff range. -/
theorem norm_sourceDirectTaylorH10StrictHighComplement_apply_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x‖ ≤ ‖x‖ := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hprojection :
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin =
        K.starProjection := by
    simpa only [K] using
      (sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq e M tau)
  rw [sourceDirectTaylorH10StrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.id_apply, hprojection]
  change ‖x - K.starProjection x‖ ≤ ‖x‖
  simpa only [Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply] using Kᗮ.norm_starProjection_apply_le x

/-- The direct-Taylor smooth-core compression has the weak threshold upper
bound on the measurable strict-high complement. -/
theorem sq_norm_sourceDirectTaylorH10Compression_strictHighComplement_upper
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x)‖ ^ 2 ≤
      tau ^ 2 *
        ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x‖ ^ 2 := by
  apply sq_norm_sourceDirectTaylorH10Compression_le_onPositiveCutoffRange_orthogonal
    e M (tau ^ 2)
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hprojection :
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin =
        K.starProjection := by
    simpa only [K] using
      (sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq e M tau)
  change (sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x ∈ Kᗮ
  rw [sourceDirectTaylorH10StrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.id_apply, hprojection]
  change x - K.starProjection x ∈ Kᗮ
  exact Submodule.sub_starProjection_mem_orthogonal (K := K) x

/-- With a nonnegative threshold, the squared strict-complement estimate is
the corresponding ordinary `H^10` norm contraction. -/
theorem norm_sourceDirectTaylorH10Compression_strictHighComplement_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {tau : ℝ}
    (htau : 0 ≤ tau) (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x)‖ ≤
      tau * ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg htau (norm_nonneg _))).mp
  simpa only [mul_pow] using
    (sq_norm_sourceDirectTaylorH10Compression_strictHighComplement_upper e M tau x)

end

end MMNNTrain
