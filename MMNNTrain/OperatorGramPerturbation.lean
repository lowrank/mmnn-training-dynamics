import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Elementary deterministic perturbation estimates for Hilbert-space output
Gram operators.  This file deliberately has no MMNN-specific assumptions.
-/

namespace MMNNTrain

open scoped InnerProduct

noncomputable section

/-- If a Hilbert-space operator `S` has norm at most one and `H` is within
operator-norm error `ε`, their output Gram operators differ by at most
`2 ε + ε²`. -/
theorem opNorm_comp_adjoint_sub_le_two_mul_add_sq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (S H : E →L[ℝ] F) (ε : ℝ)
    (hS : ‖S‖ ≤ 1) (hclose : ‖S - H‖ ≤ ε) :
    ‖S.comp (ContinuousLinearMap.adjoint S) -
        H.comp (ContinuousLinearMap.adjoint H)‖ ≤ 2 * ε + ε ^ 2 := by
  have hε : 0 ≤ ε := (norm_nonneg (S - H)).trans hclose
  have hH : ‖H‖ ≤ 1 + ε := by
    calc
      ‖H‖ = ‖S - (S - H)‖ := by
        congr 1
        module
      _ ≤ ‖S‖ + ‖S - H‖ := norm_sub_le _ _
      _ ≤ 1 + ε := add_le_add hS hclose
  have hdecomp :
      S.comp (ContinuousLinearMap.adjoint S) -
          H.comp (ContinuousLinearMap.adjoint H) =
        (S - H).comp (ContinuousLinearMap.adjoint S) +
          H.comp (ContinuousLinearMap.adjoint (S - H)) := by
    ext x
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    module
  rw [hdecomp]
  have hfirst : ‖(S - H).comp (ContinuousLinearMap.adjoint S)‖ ≤ ε := by
    calc
      ‖(S - H).comp (ContinuousLinearMap.adjoint S)‖ ≤
          ‖S - H‖ * ‖ContinuousLinearMap.adjoint S‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖S - H‖ * ‖S‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ε * 1 := mul_le_mul hclose hS (norm_nonneg _) hε
      _ = ε := by ring
  have hsecond : ‖H.comp (ContinuousLinearMap.adjoint (S - H))‖ ≤
      (1 + ε) * ε := by
    calc
      ‖H.comp (ContinuousLinearMap.adjoint (S - H))‖ ≤
          ‖H‖ * ‖ContinuousLinearMap.adjoint (S - H)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖H‖ * ‖S - H‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ (1 + ε) * ε := mul_le_mul hH hclose (norm_nonneg _) (by linarith)
  calc
    ‖(S - H).comp (ContinuousLinearMap.adjoint S) +
        H.comp (ContinuousLinearMap.adjoint (S - H))‖ ≤
        ‖(S - H).comp (ContinuousLinearMap.adjoint S)‖ +
          ‖H.comp (ContinuousLinearMap.adjoint (S - H))‖ := norm_add_le _ _
    _ ≤ ε + (1 + ε) * ε := add_le_add hfirst hsecond
    _ = 2 * ε + ε ^ 2 := by ring

end

end MMNNTrain
