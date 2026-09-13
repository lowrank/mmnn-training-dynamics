import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Codomain-Gram eigenvector intertwining

These elementary finite-dimensional facts transport positive spectral data of
`H†H` to the codomain Gram operator `HH†`.  They do not supply a singular-value
lower bound or select five directions.
-/

namespace MMNNTrain

/-- Mapping an `H†H` eigenvector through `H` gives an `HH†` eigenvector with
the same eigenvalue. -/
theorem map_adjoint_comp_self_eigenvector_to_self_comp_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (H : E →ₗ[ℝ] F) {a : ℝ} {x : E} (hx : (H.adjoint ∘ₗ H) x = a • x) :
    (H ∘ₗ H.adjoint) (H x) = a • H x := by
  change H ((H.adjoint ∘ₗ H) x) = a • H x
  rw [hx, H.map_smul]

/-- A positive `H†H` eigenvalue prevents a nonzero eigenvector from being
annihilated by `H`. -/
theorem map_ne_zero_of_adjoint_comp_self_eigenvector_of_pos
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (H : E →ₗ[ℝ] F) {a : ℝ} {x : E} (ha : 0 < a) (hx : x ≠ 0)
    (heigen : (H.adjoint ∘ₗ H) x = a • x) : H x ≠ 0 := by
  intro hHx
  have hzero : a • x = 0 := by
    rw [← heigen]
    simp [LinearMap.comp_apply, hHx]
  exact (smul_ne_zero (ne_of_gt ha) hx) hzero

/-- The inner product of two images is controlled by the `H†H` eigenvalue of
the second vector.  Thus orthogonal input eigenvectors have orthogonal images. -/
theorem inner_map_map_eq_eigenvalue_mul_inner_of_adjoint_comp_self_eigenvector
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (H : E →ₗ[ℝ] F) {a : ℝ} {x y : E} (hy : (H.adjoint ∘ₗ H) y = a • y) :
    inner ℝ (H x) (H y) = a * inner ℝ x y := by
  calc
    inner ℝ (H x) (H y) = inner ℝ x (H.adjoint (H y)) :=
      (LinearMap.adjoint_inner_right H x (H y)).symm
    _ = inner ℝ x ((H.adjoint ∘ₗ H) y) := by rfl
    _ = inner ℝ x (a • y) := by rw [hy]
    _ = a * inner ℝ x y := by rw [inner_smul_right]

end MMNNTrain
