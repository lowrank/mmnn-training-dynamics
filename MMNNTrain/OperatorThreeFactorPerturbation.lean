import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Elementary operator-norm control for a product of three bounded maps.
This is the deterministic approximation interface for products such as
`Kc.sqrt.comp (multiplication v).comp Ks.sqrt`.
-/

namespace MMNNTrain

noncomputable section

/-- A three-factor product is stable under operator-norm perturbations of its factors. -/
theorem opNorm_threeFactor_comp_sub_le
    {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A A' : G →L[ℝ] H) (B B' : F →L[ℝ] G) (C C' : E →L[ℝ] F)
    (εA εB εC a' b b' c : ℝ)
    (hAdiff : ‖A - A'‖ ≤ εA) (hBdiff : ‖B - B'‖ ≤ εB) (hCdiff : ‖C - C'‖ ≤ εC)
    (hA'norm : ‖A'‖ ≤ a') (hBnorm : ‖B‖ ≤ b) (hB'norm : ‖B'‖ ≤ b') (hCnorm : ‖C‖ ≤ c) :
    ‖A.comp (B.comp C) - A'.comp (B'.comp C')‖ ≤
      εA * b * c + a' * εB * c + a' * b' * εC := by
  have hεA : 0 ≤ εA := (norm_nonneg (A - A')).trans hAdiff
  have hεB : 0 ≤ εB := (norm_nonneg (B - B')).trans hBdiff
  have hεC : 0 ≤ εC := (norm_nonneg (C - C')).trans hCdiff
  have ha' : 0 ≤ a' := (norm_nonneg A').trans hA'norm
  have hb : 0 ≤ b := (norm_nonneg B).trans hBnorm
  have hb' : 0 ≤ b' := (norm_nonneg B').trans hB'norm
  have hc : 0 ≤ c := (norm_nonneg C).trans hCnorm
  have hdecomp :
      A.comp (B.comp C) - A'.comp (B'.comp C') =
        (A - A').comp (B.comp C) + A'.comp ((B - B').comp C) +
          A'.comp (B'.comp (C - C')) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, map_sub]
    module
  rw [hdecomp]
  have hfirst : ‖(A - A').comp (B.comp C)‖ ≤ εA * b * c := by
    calc
      ‖(A - A').comp (B.comp C)‖ ≤ ‖A - A'‖ * ‖B.comp C‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ εA * b * c := by
        calc
          ‖A - A'‖ * ‖B.comp C‖ ≤ ‖A - A'‖ * (‖B‖ * ‖C‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ εA * (b * c) := by gcongr
          _ = εA * b * c := by ring
  have hsecond : ‖A'.comp ((B - B').comp C)‖ ≤ a' * εB * c := by
    calc
      ‖A'.comp ((B - B').comp C)‖ ≤ ‖A'‖ * ‖(B - B').comp C‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ a' * εB * c := by
        calc
          ‖A'‖ * ‖(B - B').comp C‖ ≤ ‖A'‖ * (‖B - B'‖ * ‖C‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ a' * (εB * c) := by gcongr
          _ = a' * εB * c := by ring
  have hthird : ‖A'.comp (B'.comp (C - C'))‖ ≤ a' * b' * εC := by
    calc
      ‖A'.comp (B'.comp (C - C'))‖ ≤ ‖A'‖ * ‖B'.comp (C - C')‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ a' * b' * εC := by
        calc
          ‖A'‖ * ‖B'.comp (C - C')‖ ≤ ‖A'‖ * (‖B'‖ * ‖C - C'‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ a' * (b' * εC) := by gcongr
          _ = a' * b' * εC := by ring
  calc
    ‖(A - A').comp (B.comp C) + A'.comp ((B - B').comp C) +
        A'.comp (B'.comp (C - C'))‖ ≤
        ‖(A - A').comp (B.comp C)‖ + ‖A'.comp ((B - B').comp C)‖ +
          ‖A'.comp (B'.comp (C - C'))‖ := by
      calc
        ‖(A - A').comp (B.comp C) + A'.comp ((B - B').comp C) +
            A'.comp (B'.comp (C - C'))‖ =
            ‖(A - A').comp (B.comp C) +
              (A'.comp ((B - B').comp C) + A'.comp (B'.comp (C - C')))‖ := by
                rw [add_assoc]
        _ ≤ ‖(A - A').comp (B.comp C)‖ +
            ‖A'.comp ((B - B').comp C) + A'.comp (B'.comp (C - C'))‖ := norm_add_le _ _
        _ ≤ ‖(A - A').comp (B.comp C)‖ +
            (‖A'.comp ((B - B').comp C)‖ + ‖A'.comp (B'.comp (C - C'))‖) := by
              gcongr
              exact norm_add_le _ _
        _ = ‖(A - A').comp (B.comp C)‖ + ‖A'.comp ((B - B').comp C)‖ +
            ‖A'.comp (B'.comp (C - C'))‖ := by ring
    _ ≤ εA * b * c + a' * εB * c + a' * b' * εC := by
      gcongr

end

end MMNNTrain
