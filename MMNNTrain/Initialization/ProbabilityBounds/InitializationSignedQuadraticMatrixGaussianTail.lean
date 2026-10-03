import MMNNTrain.Initialization.ProbabilityBounds.InitializationSignedQuadraticGaussianChernoff
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeRotationInvariance
import Mathlib.Analysis.Matrix.PosDef

/-!
# Signed spectral tails for centered Gaussian quadratic forms

This is the exact signed-eigenvalue route for a general real symmetric quadratic polynomial, not
the positive-semidefinite energy majorant.  The determinant/Chernoff cost is the squared spectral
mass.  The only width-uniform inputs left to a caller are bounds on the eigenvalue square-sum and
the Chernoff half-domain.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- Center a Hermitian quadratic form using the exact variance `1 / 3` of each initialized
standardized amplitude coordinate. -/
def sourceInitialHiddenQuadraticHermitianCenteredForm
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  sourceInitialHiddenQuadraticMatrixForm Q xi - (1 / 3 : ℝ) * Q.trace

/-- The orthonormal eigenbasis of a real Hermitian matrix, without a positivity assumption. -/
noncomputable def sourceInitialHiddenSignedQuadraticEigenbasis
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (InitialAmplitudeEuclideanSpace n) :=
  hQ.eigenvectorBasis

/-- The orthogonal coordinate map associated with the signed eigenbasis. -/
noncomputable def sourceInitialHiddenSignedQuadraticDiagonalizer
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian) :
    InitialAmplitudeEuclideanSpace n ≃ₗᵢ[ℝ] InitialAmplitudeEuclideanSpace n :=
  (sourceInitialHiddenSignedQuadraticEigenbasis Q hQ).repr

/-- Real signed eigenvalues indexed by the Hermitian eigenbasis. -/
noncomputable def sourceInitialHiddenSignedQuadraticEigenvalue
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian) : Fin n → ℝ :=
  hQ.eigenvalues

/-- A real Hermitian matrix diagonalizes its Euclidean quadratic form with signed eigenvalues. -/
theorem sourceInitialHiddenQuadraticMatrixForm_eq_sum_signedEigenvalue_sq
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm Q xi =
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k *
        (sourceInitialHiddenSignedQuadraticDiagonalizer Q hQ xi) k ^ 2 := by
  let b := sourceInitialHiddenSignedQuadraticEigenbasis Q hQ
  let U := sourceInitialHiddenSignedQuadraticDiagonalizer Q hQ
  let lambda := sourceInitialHiddenSignedQuadraticEigenvalue Q hQ
  have heigen (i : Fin n) : Q.toEuclideanLin (b i) = lambda i • b i := by
    change Q.toEuclideanLin (hQ.eigenvectorBasis i) = hQ.eigenvalues i • hQ.eigenvectorBasis i
    rw [Matrix.toLpLin_apply, ← WithLp.toLp_smul]
    congr 1
    exact hQ.mulVec_eigenvectorBasis i
  have himage : Q.toEuclideanLin xi = b.repr.symm
      (WithLp.toLp 2 fun i ↦ lambda i * (U xi) i) := by
    calc
      Q.toEuclideanLin xi = Q.toEuclideanLin (b.repr.symm (b.repr xi)) := by
        rw [b.repr.symm_apply_apply]
      _ = Q.toEuclideanLin (∑ i, (b.repr xi) i • b i) := by rw [b.sum_repr_symm]
      _ = ∑ i, (b.repr xi) i • Q.toEuclideanLin (b i) := by simp_rw [map_sum, map_smul]
      _ = ∑ i, (b.repr xi) i • (lambda i • b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [heigen]
      _ = ∑ i, (lambda i * (b.repr xi) i) • b i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul]
        ring_nf
      _ = b.repr.symm (WithLp.toLp 2 fun i ↦ lambda i * (b.repr xi) i) := by
        exact b.sum_repr_symm (WithLp.toLp 2 fun i ↦ lambda i * (b.repr xi) i)
      _ = b.repr.symm (WithLp.toLp 2 fun i ↦ lambda i * (U xi) i) := by rfl
  change inner ℝ xi (Q.toEuclideanLin xi) = ∑ i, lambda i * (U xi) i ^ 2
  calc
    inner ℝ xi (Q.toEuclideanLin xi) =
        inner ℝ (b.repr xi) (b.repr (Q.toEuclideanLin xi)) :=
      (b.repr.inner_map_map xi (Q.toEuclideanLin xi)).symm
    _ = inner ℝ (b.repr xi) (WithLp.toLp 2 fun i ↦ lambda i * (b.repr xi) i) := by
      rw [himage, b.repr.apply_symm_apply]
      rfl
    _ = ∑ i, lambda i * (b.repr xi) i ^ 2 := by
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring_nf

/-- In signed spectral coordinates, the Gaussian-centered quadratic form is the weighted sum of
centered squares. The trace identity is what cancels its deterministic expectation. -/
theorem sourceInitialHiddenQuadraticHermitianCenteredForm_eq_sum_signedCenteredSquares
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticHermitianCenteredForm Q xi =
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k *
        ((sourceInitialHiddenSignedQuadraticDiagonalizer Q hQ xi) k ^ 2 - 1 / 3) := by
  rw [sourceInitialHiddenQuadraticHermitianCenteredForm,
    sourceInitialHiddenQuadraticMatrixForm_eq_sum_signedEigenvalue_sq Q hQ xi,
    hQ.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id]
  simp_rw [mul_sub]
  have htraceTerm : (1 / 3 : ℝ) * (∑ k, (hQ.eigenvalues k : ℝ)) =
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k * (1 / 3 : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [sourceInitialHiddenSignedQuadraticEigenvalue]
    norm_num
    ring_nf
  simp only [id_eq]
  rw [htraceTerm, ← Finset.sum_sub_distrib]

/-- Exact one-sided signed Chernoff tail for a centered quadratic form with arbitrary positive or
negative eigenvalues. The upper bound is independent of ambient dimension except through the
Frobenius spectral budget `sum λ²`. -/
theorem measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_ge_le_exp
    {n r : ℕ} (hn : n ≠ 0) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
    {threshold tau : ℝ} (htau : 0 ≤ tau)
    (hhalf : ∀ k, tau * |sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k| / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ≤
      Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) *
        ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k ^ 2) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let U := sourceInitialHiddenSignedQuadraticDiagonalizer Q hQ
  let lambda := sourceInitialHiddenSignedQuadraticEigenvalue Q hQ
  let energy : InitialAmplitudeEuclideanSpace n → ℝ := fun x ↦
    ∑ k, lambda k * (x k ^ 2 - 1 / 3)
  have hxi : AEMeasurable xi P :=
    (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  have hxiLaw : HasLaw xi (P.map xi) P := ⟨hxi, rfl⟩
  have hrotatedLaw : HasLaw (fun z ↦ U (xi z)) (P.map xi) P := by
    simpa only [U, xi, P] using
      initialization_standardizedOutputAmplitudeEuclideanVector_linearIsometry_hasLaw n r hn U
  have hcoordinate (k : Fin n) : Measurable (fun x : InitialAmplitudeEuclideanSpace n ↦ x k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).measurable
  have henergy : Measurable energy := by
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.mul ((hcoordinate k).pow_const 2 |>.sub_const (1 / 3))
  have henergySet : MeasurableSet {x : InitialAmplitudeEuclideanSpace n |
      threshold ≤ energy x} := measurableSet_le measurable_const henergy
  have hrotate : P.real {z | threshold ≤ energy (U (xi z))} =
      P.real {z | threshold ≤ energy (xi z)} := by
    calc
      P.real {z | threshold ≤ energy (U (xi z))} =
          (P.map xi).real {x | threshold ≤ energy x} := hrotatedLaw.measureReal_eq henergySet
      _ = P.real {z | threshold ≤ energy (xi z)} := (hxiLaw.measureReal_eq henergySet).symm
  have hcentered (z : InitializationCoordinate n r → ℝ) :
      sourceInitialHiddenQuadraticHermitianCenteredForm Q (xi z) = energy (U (xi z)) := by
    simpa only [xi, U, lambda, energy] using
      sourceInitialHiddenQuadraticHermitianCenteredForm_eq_sum_signedCenteredSquares Q hQ (xi z)
  have htail := initialization_standardizedOutputAmplitude_centered_signed_weighted_sq_measureReal_ge_le_exp
    n r hn lambda threshold tau htau (fun k ↦ by
      calc
        tau * lambda k / 3 ≤ tau * |lambda k| / 3 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_abs_self _) htau) (by norm_num)
        _ ≤ 1 / 2 := by simpa only [lambda] using hhalf k)
  have hevent : {z | threshold ≤
      sourceInitialHiddenQuadraticHermitianCenteredForm Q (xi z)} =
      {z | threshold ≤ energy (U (xi z))} := by
    ext z
    change (threshold ≤ sourceInitialHiddenQuadraticHermitianCenteredForm Q (xi z)) ↔
      (threshold ≤ energy (U (xi z)))
    rw [hcentered z]
  calc
    P.real {z | threshold ≤ sourceInitialHiddenQuadraticHermitianCenteredForm Q (xi z)} =
        P.real {z | threshold ≤ energy (U (xi z))} := by rw [hevent]
    _ = P.real {z | threshold ≤ energy (xi z)} := hrotate
    _ ≤ Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) * ∑ k, lambda k ^ 2) := by
      simpa [P, xi, energy, lambda, initializationStandardizedOutputAmplitudeEuclideanVector,
        Finset.mul_sum] using htail

/- Negating a Hermitian coefficient matrix negates its centered quadratic form exactly. -/
theorem sourceInitialHiddenQuadraticHermitianCenteredForm_neg
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticHermitianCenteredForm (-Q) xi =
      -sourceInitialHiddenQuadraticHermitianCenteredForm Q xi := by
  rw [sourceInitialHiddenQuadraticHermitianCenteredForm,
    sourceInitialHiddenQuadraticHermitianCenteredForm,
    show -Q = (-1 : ℝ) • Q by simp,
    sourceInitialHiddenQuadraticMatrixForm_smul, Matrix.trace_smul]
  norm_num
  ring

/-- The same Chernoff estimate controls the lower tail. The spectral schedule is stated for
`-Q` explicitly, avoiding a hidden appeal to conventions for ordering signed eigenvalues. -/
theorem measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_le_neg_exp
    {n r : ℕ} (hn : n ≠ 0) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
    {threshold tau : ℝ} (htau : 0 ≤ tau)
    (hhalf : ∀ k, tau * |sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k| / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ -threshold} ≤
      Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) *
        ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k ^ 2) := by
  have htail := measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_ge_le_exp
    (r := r) hn (-Q) hQ.neg (threshold := threshold) htau hhalf
  have hevent :
      {z | threshold ≤ sourceInitialHiddenQuadraticHermitianCenteredForm (-Q)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} =
      {z | sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ -threshold} := by
    ext z
    change threshold ≤ sourceInitialHiddenQuadraticHermitianCenteredForm (-Q)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ↔
      sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ -threshold
    rw [sourceInitialHiddenQuadraticHermitianCenteredForm_neg]
    constructor <;> intro h <;> simpa only [neg_neg] using (neg_le_neg h)
  simpa only [hevent] using htail

/-- A two-sided tail bound for a centered signed quadratic form. Both spectral budgets and
half-domain conditions are visible; in applications they are consequences of bounds on the
eigenvalue magnitudes of the conditional score matrix. -/
theorem measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_abs_gt_le
    {n r : ℕ} (hn : n ≠ 0) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
    {threshold tau : ℝ} (htau : 0 ≤ tau)
    (hhalfPos : ∀ k, tau * |sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k| / 3 ≤ 1 / 2)
    (hhalfNeg : ∀ k, tau * |sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k| / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold < |sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)|} ≤
      Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) *
        ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k ^ 2) +
      Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) *
        ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k ^ 2) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hplus := measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_ge_le_exp
    (r := r) hn Q hQ (threshold := threshold) htau hhalfPos
  have hminus := measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_le_neg_exp
    (r := r) hn Q hQ (threshold := threshold) htau hhalfNeg
  have hsubset : {z | threshold < |sourceInitialHiddenQuadraticHermitianCenteredForm Q
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)|} ⊆
      {z | threshold ≤ sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ∪
      {z | sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ -threshold} := by
    intro z hz
    change threshold < |sourceInitialHiddenQuadraticHermitianCenteredForm Q
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)| at hz
    by_cases hnonneg : 0 ≤ sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    · left
      rw [abs_of_nonneg hnonneg] at hz
      change threshold ≤ sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
      exact hz.le
    · right
      have hneg : sourceInitialHiddenQuadraticHermitianCenteredForm Q
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) < 0 := lt_of_not_ge hnonneg
      rw [abs_of_neg hneg] at hz
      change sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ -threshold
      linarith
  calc
    P.real {z | threshold < |sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)|} ≤
      P.real ({z | threshold ≤ sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ∪
      {z | sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ -threshold}) :=
      measureReal_mono hsubset (measure_ne_top P _)
    _ ≤ P.real {z | threshold ≤ sourceInitialHiddenQuadraticHermitianCenteredForm Q
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} +
        P.real {z | sourceInitialHiddenQuadraticHermitianCenteredForm Q
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ -threshold} :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add hplus hminus

/-- The same signed spectral tail is immediately available for the symmetric part of any literal
quadratic coefficient matrix. This is the form used by the exact first-kick score decomposition. -/
theorem measureReal_sourceInitialHiddenQuadraticCenteredSymmetricForm_ge_le_exp
    {n r : ℕ} (hn : n ≠ 0) (C : Matrix (Fin n) (Fin n) ℝ)
    {threshold tau : ℝ} (htau : 0 ≤ tau)
    (hhalf : ∀ k, tau * |sourceInitialHiddenSignedQuadraticEigenvalue
      (sourceInitialHiddenQuadraticSymmetricPart C)
      (sourceInitialHiddenQuadraticSymmetricPart_isHermitian C) k| / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ sourceInitialHiddenQuadraticCenteredSymmetricForm C
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} ≤
      Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) *
        ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
          (sourceInitialHiddenQuadraticSymmetricPart C)
          (sourceInitialHiddenQuadraticSymmetricPart_isHermitian C) k ^ 2) := by
  simpa only [sourceInitialHiddenQuadraticCenteredSymmetricForm,
    sourceInitialHiddenQuadraticHermitianCenteredForm] using
      measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_ge_le_exp hn
        (sourceInitialHiddenQuadraticSymmetricPart C)
        (sourceInitialHiddenQuadraticSymmetricPart_isHermitian C) htau hhalf

#print axioms measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_ge_le_exp

end

end MMNNTrain
