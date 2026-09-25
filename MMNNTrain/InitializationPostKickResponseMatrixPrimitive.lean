import MMNNTrain.TangentAlgebra

/-!
# Minimal post-kick response and matrix-field primitives

These two finite sums are the cosine response and its sine-weighted matrix
derivative.  They are self-contained: the larger, currently untracked
fixed-point Gaussian-tail development is not a dependency of deterministic
post-kick transport.
-/

namespace MMNNTrain

noncomputable section

/-- Projection of the outer-weight cosine response onto a hidden direction. -/
def postKickAnchoredResponseProjection {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A : Fin n → ℝ) : ℝ :=
  ∑ k, ((∑ i, u i * W k i) *
    Real.cos (B k + ∑ i, W k i * z i)) * A k

/-- Quadratic projection of the sine-weighted outer-row matrix field. -/
def postKickAnchoredMatrixFieldQuadratic {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A : Fin n → ℝ) : ℝ :=
  ∑ k, ((∑ i, u i * W k i) ^ 2 *
    Real.sin (B k + ∑ i, W k i * z i)) * A k

/-- Finite-dimensional Cauchy--Schwarz for the row and response projections. -/
theorem postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy
    {r : ℕ} (u w : Fin r → ℝ) :
    |∑ i, u i * w i| ≤
      Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) u w
  have hu : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt := Real.sqrt_le_sqrt h
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu] using hsqrt

#print axioms postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy

end

end MMNNTrain
