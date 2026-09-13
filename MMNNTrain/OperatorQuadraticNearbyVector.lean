import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Deterministic extension of a quadratic lower bound from one Hilbert-space
vector to a nearby vector.  This is the elementary low-spectral-residual
interface used later for MMNN covariance; it contains no probabilistic claim.
-/

namespace MMNNTrain

open scoped InnerProduct

noncomputable section

/-- A positive self-adjoint operator with norm at most `L` preserves a lower
quadratic bound at a nearby vector, with cross-term loss scaled by `L`. -/
theorem quadratic_lower_of_nearby_vector_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : E →L[ℝ] E) (hself : IsSelfAdjoint C)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (C u) u) (L : ℝ) (hnorm : ‖C‖ ≤ L)
    (κ : ℝ) (f g : E) (hlower : κ * ‖g‖ ^ 2 ≤ inner ℝ (C g) g) :
    κ * ‖g‖ ^ 2 - 2 * L * ‖g‖ * ‖f - g‖ ≤ inner ℝ (C f) f := by
  have hcross (u v : E) : inner ℝ (C u) v = inner ℝ (C v) u := by
    calc
      inner ℝ (C u) v = inner ℝ u (ContinuousLinearMap.adjoint C v) :=
        (ContinuousLinearMap.adjoint_inner_right C u v).symm
      _ = inner ℝ u (C v) := by rw [hself.adjoint_eq]
      _ = inner ℝ (C v) u := real_inner_comm _ _
  have hquadratic (u v : E) :
      inner ℝ (C (u + v)) (u + v) =
        inner ℝ (C u) u + 2 * inner ℝ (C u) v + inner ℝ (C v) v := by
    simp only [map_add, inner_add_left, inner_add_right]
    rw [hcross v u]
    ring
  have hsplit : f = g + (f - g) := by module
  have hquadratic_fg :
      inner ℝ (C f) f =
          inner ℝ (C g) g + 2 * inner ℝ (C g) (f - g) +
          inner ℝ (C (f - g)) (f - g) := by
    calc
      inner ℝ (C f) f =
          inner ℝ (C (g + (f - g))) (g + (f - g)) :=
        congrArg₂ (inner ℝ) (congrArg C hsplit) hsplit
      _ = _ := hquadratic g (f - g)
  have habs : |inner ℝ (C g) (f - g)| ≤ L * ‖g‖ * ‖f - g‖ := by
    calc
      |inner ℝ (C g) (f - g)| ≤ ‖C g‖ * ‖f - g‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖g‖) * ‖f - g‖ := by
        gcongr
        exact C.le_opNorm g
      _ ≤ (L * ‖g‖) * ‖f - g‖ := by gcongr
      _ = L * ‖g‖ * ‖f - g‖ := by ring
  have hcross_lower :
      -(L * ‖g‖ * ‖f - g‖) ≤ inner ℝ (C g) (f - g) :=
    neg_le_of_abs_le habs
  have hcross_scaled :
      -(2 * L * ‖g‖ * ‖f - g‖) ≤ 2 * inner ℝ (C g) (f - g) := by
    linarith
  rw [hquadratic_fg]
  nlinarith [hpositive (f - g)]

/-- A positive self-adjoint operator of norm at most one preserves a lower
quadratic bound at a nearby vector, with the explicit cross-term loss. -/
theorem quadratic_lower_of_nearby_vector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : E →L[ℝ] E) (hself : IsSelfAdjoint C)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (C u) u) (hnorm : ‖C‖ ≤ 1)
    (κ : ℝ) (f g : E) (hlower : κ * ‖g‖ ^ 2 ≤ inner ℝ (C g) g) :
    κ * ‖g‖ ^ 2 - 2 * ‖g‖ * ‖f - g‖ ≤ inner ℝ (C f) f := by
  simpa using quadratic_lower_of_nearby_vector_of_norm_le C hself hpositive 1 hnorm κ f g hlower

end

end MMNNTrain
