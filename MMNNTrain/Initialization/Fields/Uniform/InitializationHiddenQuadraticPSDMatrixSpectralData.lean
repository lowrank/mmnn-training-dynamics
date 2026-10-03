import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticEnergyMajorant
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticSpectralRotationConstructor
import Mathlib.Analysis.Matrix.PosDef

/-!
Concrete finite-dimensional spectral data for positive semidefinite hidden
quadratic majorants.

Mathlib's Hermitian matrix eigenbasis supplies the actual orthogonal change of
coordinates.  In particular, the data below do not leave a diagonalizer or a
quadratic-form identity as an interface.  The existing initialization-law
rotation theorem supplies the remaining law-invariance field.

The final energy-majorant specialization exposes the eigenvalue sum as the
literal matrix trace, and then as the finite coefficient energy already
calculated for the hidden-kick remainder.
-/

namespace MMNNTrain

open scoped BigOperators

noncomputable section

/-- The Hermitian eigenbasis of a real positive semidefinite finite matrix. -/
noncomputable def sourceInitialHiddenQuadraticPSDMatrixEigenbasis
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    OrthonormalBasis (Fin n) ℝ (InitialAmplitudeEuclideanSpace n) :=
  hQ.isHermitian.eigenvectorBasis

/-- The orthogonal coordinate map associated with the PSD matrix eigenbasis. -/
noncomputable def sourceInitialHiddenQuadraticPSDMatrixDiagonalizer
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    InitialAmplitudeEuclideanSpace n ≃ₗᵢ[ℝ] InitialAmplitudeEuclideanSpace n :=
  (sourceInitialHiddenQuadraticPSDMatrixEigenbasis Q hQ).repr

/-- The real eigenvalue family of the PSD matrix, indexed by its Hermitian
eigenbasis. -/
noncomputable def sourceInitialHiddenQuadraticPSDMatrixEigenvalue
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) : Fin n → ℝ :=
  hQ.isHermitian.eigenvalues

/-- Every concrete PSD spectral coordinate is nonnegative. -/
theorem sourceInitialHiddenQuadraticPSDMatrixEigenvalue_nonneg
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) (i : Fin n) :
    0 ≤ sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i := by
  exact hQ.eigenvalues_nonneg i

/-- The Euclidean realization of the matrix sends each Hermitian eigenvector
to the corresponding real eigenvalue multiple. -/
theorem sourceInitialHiddenQuadraticPSDMatrix_toEuclideanLin_apply_eigenbasis
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) (i : Fin n) :
    Q.toEuclideanLin (sourceInitialHiddenQuadraticPSDMatrixEigenbasis Q hQ i) =
      sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i •
        sourceInitialHiddenQuadraticPSDMatrixEigenbasis Q hQ i := by
  change Q.toEuclideanLin (hQ.isHermitian.eigenvectorBasis i) =
    hQ.isHermitian.eigenvalues i • hQ.isHermitian.eigenvectorBasis i
  rw [Matrix.toLpLin_apply, ← WithLp.toLp_smul]
  congr 1
  exact hQ.isHermitian.mulVec_eigenvectorBasis i

/-- The Hermitian eigenbasis gives the exact action of `Q` on arbitrary
Euclidean source-amplitude coordinates. -/
theorem sourceInitialHiddenQuadraticPSDMatrix_toEuclideanLin_apply_eq_spectral
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (xi : InitialAmplitudeEuclideanSpace n) :
    Q.toEuclideanLin xi =
      (sourceInitialHiddenQuadraticPSDMatrixEigenbasis Q hQ).repr.symm
        (WithLp.toLp 2 fun i ↦
          sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i *
            (sourceInitialHiddenQuadraticPSDMatrixDiagonalizer Q hQ xi) i) := by
  let b := sourceInitialHiddenQuadraticPSDMatrixEigenbasis Q hQ
  have heigen (i : Fin n) :
      Q.toEuclideanLin (b i) =
        sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i • b i := by
    exact sourceInitialHiddenQuadraticPSDMatrix_toEuclideanLin_apply_eigenbasis Q hQ i
  calc
    Q.toEuclideanLin xi = Q.toEuclideanLin (b.repr.symm (b.repr xi)) := by
      rw [b.repr.symm_apply_apply]
    _ = Q.toEuclideanLin (∑ i, (b.repr xi) i • b i) := by
      rw [b.sum_repr_symm]
    _ = ∑ i, (b.repr xi) i • Q.toEuclideanLin (b i) := by
      simp_rw [map_sum, map_smul]
    _ = ∑ i, (b.repr xi) i •
        (sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i • b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [heigen]
    _ = ∑ i, (sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i *
        (b.repr xi) i) • b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul]
      ring
    _ = b.repr.symm (WithLp.toLp 2 fun i ↦
        sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i * (b.repr xi) i) := by
      simpa only [PiLp.toLp_apply] using
        b.sum_repr_symm (WithLp.toLp 2 fun i ↦
          sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i * (b.repr xi) i)
    _ = (sourceInitialHiddenQuadraticPSDMatrixEigenbasis Q hQ).repr.symm
        (WithLp.toLp 2 fun i ↦
          sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i *
            (sourceInitialHiddenQuadraticPSDMatrixDiagonalizer Q hQ xi) i) := by
      rfl

/-- The PSD Hermitian coordinate change diagonalizes the matrix quadratic form
exactly. -/
theorem sourceInitialHiddenQuadraticMatrixForm_eq_sum_PSDMatrixEigenvalue_sq
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm Q xi =
      ∑ i, sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i *
        (sourceInitialHiddenQuadraticPSDMatrixDiagonalizer Q hQ xi) i ^ 2 := by
  let b := sourceInitialHiddenQuadraticPSDMatrixEigenbasis Q hQ
  let U := sourceInitialHiddenQuadraticPSDMatrixDiagonalizer Q hQ
  let lambda := sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ
  have himage := sourceInitialHiddenQuadraticPSDMatrix_toEuclideanLin_apply_eq_spectral Q hQ xi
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
      simp only [Real.inner_apply, PiLp.toLp_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- A finite PSD matrix supplies all spectral fields for the hidden
quadratic-tail reduction.  Rotation invariance is inherited from the actual
standardized initialization law. -/
noncomputable def sourceInitialHiddenQuadraticPSDMatrixSpectralDiagonalization
    {n r : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) (hn : n ≠ 0) :
    HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q :=
  hasSourceInitialHiddenQuadraticSpectralDiagonalization_of_rotation hn Q
    (sourceInitialHiddenQuadraticPSDMatrixDiagonalizer Q hQ)
    (sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ) hQ
    (sourceInitialHiddenQuadraticPSDMatrixEigenvalue_nonneg Q hQ)
    (sourceInitialHiddenQuadraticMatrixForm_eq_sum_PSDMatrixEigenvalue_sq Q hQ)

/-- The concrete Hermitian eigenvalue sum is exactly the ordinary finite
matrix trace. -/
theorem sourceInitialHiddenQuadraticPSDMatrixEigenvalue_sum_eq_trace
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    (∑ i, sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i) = Q.trace := by
  change (∑ i, hQ.isHermitian.eigenvalues i) = Q.trace
  exact hQ.isHermitian.trace_eq_sum_eigenvalues.symm

/-- The spectral record produced from a PSD matrix retains its exact
eigenvalue-sum-to-trace identity. -/
theorem sourceInitialHiddenQuadraticPSDMatrixSpectralDiagonalization_eigenvalue_sum_eq_trace
    {n r : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) (hn : n ≠ 0) :
    (∑ i,
      ((sourceInitialHiddenQuadraticPSDMatrixSpectralDiagonalization (r := r) Q hQ hn).eigenvalue i)) =
      Q.trace := by
  exact sourceInitialHiddenQuadraticPSDMatrixEigenvalue_sum_eq_trace Q hQ

/-- The literal coefficient-energy majorant has concrete Hermitian spectral
data, with no diagonalization premise left to a caller. -/
noncomputable def sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (hn : n ≠ 0) :
    HasSourceInitialHiddenQuadraticSpectralDiagonalization n r
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e) :=
  sourceInitialHiddenQuadraticPSDMatrixSpectralDiagonalization
    (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e)
    (posSemidef_sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e) hn

/-- The energy-majorant spectral record has eigenvalue sum equal to its
ordinary finite matrix trace. -/
theorem sourceInitialHiddenKickQuadraticEnergyMajorantSpectral_eigenvalue_sum_eq_trace
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (hn : n ≠ 0) :
    (∑ i,
      ((sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization v a e hn).eigenvalue i)) =
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace := by
  simpa only [sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization] using
    sourceInitialHiddenQuadraticPSDMatrixSpectralDiagonalization_eigenvalue_sum_eq_trace
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e)
      (posSemidef_sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e) hn

/-- The energy-majorant spectral eigenvalue sum is its already-computed
literal coefficient-energy trace. -/
theorem sourceInitialHiddenKickQuadraticEnergyMajorant_eigenvalue_sum_eq
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (hn : n ≠ 0) :
    (∑ i,
      ((sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization v a e hn).eigenvalue i)) =
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
        (5 * (n : ℝ) + ∑ j, ∑ k, ∑ l,
          (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j l k) ^ 2) := by
  calc
    (∑ i,
        ((sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization v a e hn).eigenvalue i)) =
        (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace := by
      simpa only [sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization] using
        sourceInitialHiddenQuadraticPSDMatrixSpectralDiagonalization_eigenvalue_sum_eq_trace
          (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e)
          (posSemidef_sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e) hn
    _ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
        (5 * (n : ℝ) + ∑ j, ∑ k, ∑ l,
          (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j l k) ^ 2) :=
      sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace_eq v a e

end

end MMNNTrain
