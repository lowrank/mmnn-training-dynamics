import MMNNTrain.Scaffold.LinearAlgebra.OperatorQuadraticNearbyVector
import MMNNTrain.Scaffold.LinearAlgebra.UnitSubspaceApproximation

/-!
Extension of a subspace lower form through an explicit approximation class.

This does not assert that a proper finite-dimensional subspace approximates
the full ambient unit sphere.  The approximable set is an explicit input.
-/

namespace MMNNTrain

noncomputable section

/-- A positive self-adjoint ambient operator with norm cap `L` extends a lower
form on a subspace unit sphere to every supplied unit vector that is within
`epsilon` of a unit vector in that subspace. -/
theorem quadratic_lower_on_set_of_unit_subspace_approximation_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : Submodule ℝ E) (S : Set E) (C : E →L[ℝ] E) (hself : IsSelfAdjoint C)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (C u) u) (L kappa epsilon : ℝ) (hnorm : ‖C‖ ≤ L)
    (hlower : ∀ g : U, ‖g‖ = 1 → kappa ≤ inner ℝ (C (g : E)) (g : E))
    (happrox : ∀ f : E, f ∈ S → ‖f‖ = 1 →
      ∃ g : U, ‖g‖ = 1 ∧ ‖f - (g : E)‖ ≤ epsilon) :
    ∀ f : E, f ∈ S → ‖f‖ = 1 →
      kappa - 2 * L * epsilon ≤ inner ℝ (C f) f := by
  intro f hfS hf
  obtain ⟨g, hg, hfg⟩ := happrox f hfS hf
  have hgambient : ‖(g : E)‖ = 1 := by
    simpa using hg
  have hglower : kappa * ‖(g : E)‖ ^ 2 ≤ inner ℝ (C (g : E)) (g : E) := by
    simpa [hgambient] using hlower g hg
  have hnearby := quadratic_lower_of_nearby_vector_of_norm_le C hself hpositive L hnorm kappa f
    (g : E) hglower
  rw [hgambient] at hnearby
  norm_num at hnearby
  have hL : 0 ≤ L := (norm_nonneg _).trans hnorm
  have hloss : 2 * L * ‖f - (g : E)‖ ≤ 2 * L * epsilon :=
    mul_le_mul_of_nonneg_left hfg (mul_nonneg (by norm_num) hL)
  linarith

/-- An ordinary subspace residual gives the preceding lower form after
normalization, with the explicit additional factor-two approximation loss. -/
theorem quadratic_lower_on_set_of_subspace_approximation_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : Submodule ℝ E) (S : Set E) (C : E →L[ℝ] E) (hself : IsSelfAdjoint C)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (C u) u) (L kappa epsilon : ℝ) (hepsilon : epsilon < 1)
    (hnorm : ‖C‖ ≤ L)
    (hlower : ∀ g : U, ‖g‖ = 1 → kappa ≤ inner ℝ (C (g : E)) (g : E))
    (happrox : ∀ f : E, f ∈ S → ‖f‖ = 1 → ∃ g : U, ‖f - (g : E)‖ ≤ epsilon) :
    ∀ f : E, f ∈ S → ‖f‖ = 1 →
      kappa - 4 * L * epsilon ≤ inner ℝ (C f) f := by
  have hunit : ∀ f : E, f ∈ S → ‖f‖ = 1 →
      ∃ g : U, ‖g‖ = 1 ∧ ‖f - (g : E)‖ ≤ 2 * epsilon := by
    intro f hfS hf
    obtain ⟨g, hfg⟩ := happrox f hfS hf
    exact exists_unit_subspace_approximation_of_norm_sub_le U f epsilon hepsilon hf g hfg
  have hresult := quadratic_lower_on_set_of_unit_subspace_approximation_of_norm_le U S C hself
    hpositive L kappa (2 * epsilon) hnorm hlower hunit
  convert hresult using 1
  ring_nf

/-- An orthogonal-projection residual supplies the ordinary subspace
approximation required by the lower-form transport. -/
theorem quadratic_lower_on_set_of_starProjection_residual_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (S : Set E) (C : E →L[ℝ] E)
    (hself : IsSelfAdjoint C) (hpositive : ∀ u : E, 0 ≤ inner ℝ (C u) u)
    (L kappa epsilon : ℝ) (hepsilon : epsilon < 1) (hnorm : ‖C‖ ≤ L)
    (hlower : ∀ g : U, ‖g‖ = 1 → kappa ≤ inner ℝ (C (g : E)) (g : E))
    (hresidual : ∀ f : E, f ∈ S → ‖f‖ = 1 → ‖f - U.starProjection f‖ ≤ epsilon) :
    ∀ f : E, f ∈ S → ‖f‖ = 1 →
      kappa - 4 * L * epsilon ≤ inner ℝ (C f) f := by
  refine quadratic_lower_on_set_of_subspace_approximation_of_norm_le U S C hself hpositive L
    kappa epsilon hepsilon hnorm hlower ?_
  intro f hfS hf
  refine ⟨U.orthogonalProjectionOnto f, ?_⟩
  simpa using hresidual f hfS hf

end

end MMNNTrain
