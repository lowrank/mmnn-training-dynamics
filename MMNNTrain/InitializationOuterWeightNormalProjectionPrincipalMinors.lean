import MMNNTrain.InitializationOuterWeightNormalProjectionCoordinatePositiveVolume
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
Principal-minor route to a quantitative normal-coordinate volume floor.

The compactified common-section covariance route needs a uniform lower bound
for one five-coordinate Gram determinant. Its economic finite-dimensional
input is the principal-minor identity for an idempotent projection: the
determinant of `id + t • P` depends only on the rank of `P`. The following
lemma packages that fact using Mathlib's `IsProj.eq_conj_prodMap`, so later
work need not repeat a spectral-theorem argument for every conditioning
environment.

The remaining step in this file's intended route is polynomial, rather than
pointwise: transfer the identity to `det (1 + X • P)` and apply
`Matrix.coeff_det_one_add_X_smul_eq_sum_minors` at degree five. For the
normal projector the resulting sum is `choose (finrank Vᗮ) 5`; positivity of
all Gram principal minors then gives a fixed five-coordinate volume floor.
-/

namespace MMNNTrain

noncomputable section

/-- An idempotent projection has the determinant polynomial of the identity
on its range and the zero map on its kernel. This scalar specialization is
the finite-dimensional algebraic core of the normal five-volume argument. -/
theorem LinearMap.det_id_add_smul_of_isProj
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (p : Submodule ℝ E) {f : E →ₗ[ℝ] E} (hf : LinearMap.IsProj p f) (t : ℝ) :
    LinearMap.det (LinearMap.id + t • f) = (1 + t) ^ Module.finrank ℝ p := by
  classical
  let e : p × LinearMap.ker f ≃ₗ[ℝ] E :=
    p.prodEquivOfIsCompl (LinearMap.ker f) hf.isCompl
  have hconj : f = e.conj (LinearMap.prodMap LinearMap.id 0) := by
    simpa only [e] using hf.eq_conj_prodMap
  have hsum : LinearMap.id + t • e.conj (LinearMap.prodMap LinearMap.id 0) =
      e.conj (LinearMap.prodMap ((1 + t) • LinearMap.id) LinearMap.id) := by
    ext z
    obtain ⟨u, v⟩ := e.symm z
    rw [← e.apply_symm_apply z]
    change e (u, v) + t • e (u, 0) = e ((1 + t) • u, v)
    rw [← e.map_smul, ← e.map_add]
    simp [add_smul]
  rw [hconj, hsum, LinearMap.det_conj, LinearMap.det_prodMap]
  simp [LinearMap.det_smul]

/-- Coordinate-matrix form of the projection determinant identity. -/
theorem determinant_one_add_smul_of_projection
    {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (p : Submodule ℝ (Fin r → ℝ))
    (hP : LinearMap.IsProj p P.toLin') (t : ℝ) :
    Matrix.det (1 + t • P) = (1 + t) ^ Module.finrank ℝ p := by
  calc
    Matrix.det (1 + t • P) =
        Matrix.det (LinearMap.toMatrix' (LinearMap.id + t • P.toLin')) := by
          congr 1
          simp
    _ = LinearMap.det (LinearMap.id + t • P.toLin') :=
      LinearMap.det_toMatrix' _
    _ = (1 + t) ^ Module.finrank ℝ p :=
      LinearMap.det_id_add_smul_of_isProj p hP t

/-- The full principal-minor polynomial of a finite-dimensional projection
depends only on the dimension of its range. -/
theorem determinant_one_add_X_smul_of_projection
    {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (p : Submodule ℝ (Fin r → ℝ))
    (hP : LinearMap.IsProj p P.toLin') :
    Matrix.det (1 + (Polynomial.X : ℝ[X]) • P.map Polynomial.C) =
      (1 + Polynomial.X) ^ Module.finrank ℝ p := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_univ.mono ?_
  intro t _
  simpa [Matrix.eval_det, ← Matrix.smul_eq_mul_diagonal] using
    determinant_one_add_smul_of_projection P p hP t

/-- The degree-five principal minors of a projection sum to the binomial
coefficient determined by the rank of its range. -/
theorem sum_five_principal_minors_of_projection
    {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (p : Submodule ℝ (Fin r → ℝ))
    (hP : LinearMap.IsProj p P.toLin') :
    ∑ s ∈ Finset.univ.powersetCard 5,
      (P.submatrix (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det =
        (Nat.choose (Module.finrank ℝ p) 5 : ℝ) := by
  rw [← Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    determinant_one_add_X_smul_of_projection P p hP]
  exact Polynomial.coeff_one_add_X_pow ℝ (Module.finrank ℝ p) 5

/-- Some five-coordinate principal minor of a projection is at least the
average principal-minor mass. This is purely finite and does not require an
adaptive coordinate choice after conditioning. -/
theorem exists_five_principal_minor_mul_choose_ge_of_projection
    {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (p : Submodule ℝ (Fin r → ℝ))
    (hP : LinearMap.IsProj p P.toLin') (hr : 5 ≤ r) :
    ∃ s ∈ Finset.univ.powersetCard 5,
      (Nat.choose (Module.finrank ℝ p) 5 : ℝ) ≤
        (Nat.choose r 5 : ℝ) *
          (P.submatrix (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det := by
  classical
  let U : Finset (Finset (Fin r)) := Finset.univ.powersetCard 5
  let F : Finset (Fin r) → ℝ := fun s ↦
    (P.submatrix (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det
  let S : ℝ := Nat.choose (Module.finrank ℝ p) 5
  let N : ℝ := Nat.choose r 5
  have hU : U.Nonempty := by
    dsimp only [U]
    exact Finset.powersetCard_nonempty.mpr (by simpa using hr)
  have hsum : ∑ s in U, F s = S := by
    simpa only [U, F, S] using sum_five_principal_minors_of_projection P p hP
  by_contra h
  push_neg at h
  have hstrict : (∑ s in U, N * F s) < ∑ _s in U, S := by
    apply Finset.sum_lt_sum_of_nonempty hU
    intro s hs
    exact lt_of_not_ge (h s (by simpa only [U] using hs))
  have hleft : (∑ s in U, N * F s) = N * S := by
    rw [← Finset.mul_sum, hsum]
  have hright : (∑ _s in U, S) = N * S := by
    simp only [U, N, Finset.sum_const, Finset.card_powersetCard,
      nsmul_eq_mul]
  rw [hleft, hright] at hstrict
  exact lt_irrefl _ hstrict

end

end MMNNTrain
