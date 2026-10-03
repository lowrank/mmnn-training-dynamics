import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
## Mathematical correspondence

Role: Operator-order scaffold (legacy flat location).
Mathematical content: A positive self-adjoint quadratic-form order reverses under supplied right
inverses on a real Hilbert space.
Lean entry: `inner_rightInverse_le_of_quadratic_order`.
Manuscript references (secondary): `lem: filter-perturb`, `lem: operator facts`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
Real-Hilbert inverse order for the ridge comparison.  This supplies the
finite algebraic step for which Mathlib's directly applicable C-star API is
complex-only.
-/

namespace MMNNTrain

noncomputable section

/-- A quadratic-form order passes to right inverses over a real Hilbert space
when the smaller operator is positive and self-adjoint. -/
theorem inner_rightInverse_le_of_quadratic_order
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A B RA RB : E →L[ℝ] E) (hself : IsSelfAdjoint A)
    (hpositive : ∀ x : E, 0 ≤ inner ℝ (A x) x)
    (horder : ∀ x : E, inner ℝ (A x) x ≤ inner ℝ (B x) x)
    (hAinverse : A * RA = 1) (hBinverse : B * RB = 1) (f : E) :
    inner ℝ (RB f) f ≤ inner ℝ (RA f) f := by
  let x : E := RB f
  let y : E := RA f
  have hAy : A y = f := by
    dsimp only [y]
    have h := congrArg (fun T : E →L[ℝ] E ↦ T f) hAinverse
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  have hBx : B x = f := by
    dsimp only [x]
    have h := congrArg (fun T : E →L[ℝ] E ↦ T f) hBinverse
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  have hcross (u v : E) : inner ℝ (A u) v = inner ℝ (A v) u := by
    calc
      inner ℝ (A u) v = inner ℝ u (ContinuousLinearMap.adjoint A v) :=
        (ContinuousLinearMap.adjoint_inner_right A u v).symm
      _ = inner ℝ u (A v) := by rw [hself.adjoint_eq]
      _ = inner ℝ (A v) u := real_inner_comm _ _
  have hcrossValue : inner ℝ (A y) x = inner ℝ (B x) x := by
    rw [hAy, ← hBx]
  have hcrossValue' : inner ℝ (A x) y = inner ℝ (B x) x := by
    calc
      inner ℝ (A x) y = inner ℝ (A y) x := hcross x y
      _ = inner ℝ (B x) x := hcrossValue
  have hquadratic :
      inner ℝ (A (y - x)) (y - x) =
        inner ℝ (A y) y - 2 * inner ℝ (B x) x + inner ℝ (A x) x := by
    calc
      inner ℝ (A (y - x)) (y - x) =
          inner ℝ (A y) y - inner ℝ (A y) x - inner ℝ (A x) y +
            inner ℝ (A x) x := by
        simp only [map_sub, inner_sub_left, inner_sub_right]
        ring
      _ = _ := by rw [hcrossValue, hcrossValue']; ring
  have hnonneg :
      0 ≤ inner ℝ (A y) y - 2 * inner ℝ (B x) x + inner ℝ (A x) x := by
    rw [← hquadratic]
    exact hpositive (y - x)
  have hmain : inner ℝ (B x) x ≤ inner ℝ (A y) y := by
    linarith [horder x]
  change inner ℝ x f ≤ inner ℝ y f
  calc
    inner ℝ x f = inner ℝ (B x) x := by rw [hBx, real_inner_comm]
    _ ≤ inner ℝ (A y) y := hmain
    _ = inner ℝ y f := by rw [hAy, real_inner_comm]

end

end MMNNTrain
