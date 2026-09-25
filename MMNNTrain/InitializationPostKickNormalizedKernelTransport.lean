import MMNNTrain.NormalizedTangentEnergy
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Normalized two-block tangent-kernel transport

The constant tangent block cancels.  This file records the exact operator
product-difference estimate for the moving amplitude and hidden blocks at
the dimensionless radius scale used in the manuscript.  The hypotheses are
operator bounds on the *actual* block syntheses, not a postulated kernel
perturbation bound.  Identifying these syntheses with the concrete MMNN
pointwise tangent kernel is a separate bridge.
-/

namespace MMNNTrain

noncomputable section

/-- The moving output-amplitude block of the literal pointwise tangent Gram. -/
def tangentAmplitudeBlockGram {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x y : ℝ) : ℝ :=
  ∑ k, outerFeature fixed parameters k x * outerFeature fixed parameters k y

/-- The moving hidden-parameter block of the literal pointwise tangent Gram. -/
def tangentHiddenBlockGram {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x y : ℝ) : ℝ :=
  (∑ i, hiddenTangentCoefficient fixed parameters i x *
      hiddenTangentCoefficient fixed parameters i y) +
    ∑ i, ∑ j,
      (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) *
        (hiddenTangentCoefficient fixed parameters i y * innerFeature fixed j y)

/-- Exact three-block decomposition of the concrete normalized tangent
kernel.  In differences the output-bias constant `1` cancels. -/
theorem normalizedTangentKernel_eq_block_gram {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (x y : ℝ) :
    normalizedTangentKernel fixed parameters x y =
      (1 / (n : ℝ)) *
        (1 + tangentAmplitudeBlockGram fixed parameters x y +
          tangentHiddenBlockGram fixed parameters x y) := by
  unfold normalizedTangentKernel tangentKernel trainableInner
    tangentAmplitudeBlockGram tangentHiddenBlockGram networkTangentFeature
  ring

/-- For fixed outer rows, a tangent-kernel difference contains only the
amplitude and hidden block differences. -/
theorem normalizedTangentKernel_sub_eq_moving_block_gram {n r : ℕ}
    (fixed : FixedParameters n r)
    (parameters parameters₁ : TrainableParameters n r) (x y : ℝ) :
    normalizedTangentKernel fixed parameters x y -
        normalizedTangentKernel fixed parameters₁ x y =
      (1 / (n : ℝ)) *
        ((tangentAmplitudeBlockGram fixed parameters x y -
            tangentAmplitudeBlockGram fixed parameters₁ x y) +
          (tangentHiddenBlockGram fixed parameters x y -
            tangentHiddenBlockGram fixed parameters₁ x y)) := by
  rw [normalizedTangentKernel_eq_block_gram,
    normalizedTangentKernel_eq_block_gram]
  ring

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The product-difference estimate used for each moving tangent block. -/
theorem norm_self_comp_adjoint_sub_le (T S : E →L[ℝ] F) :
    ‖T.comp (ContinuousLinearMap.adjoint T) -
        S.comp (ContinuousLinearMap.adjoint S)‖ ≤
      ‖T - S‖ * (‖T‖ + ‖S‖) := by
  have hfactor :
      T.comp (ContinuousLinearMap.adjoint T) -
          S.comp (ContinuousLinearMap.adjoint S) =
        (T - S).comp (ContinuousLinearMap.adjoint T) +
          S.comp (ContinuousLinearMap.adjoint (T - S)) := by
    ext x
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [hfactor]
  calc
    ‖(T - S).comp (ContinuousLinearMap.adjoint T) +
        S.comp (ContinuousLinearMap.adjoint (T - S))‖ ≤
      ‖(T - S).comp (ContinuousLinearMap.adjoint T)‖ +
        ‖S.comp (ContinuousLinearMap.adjoint (T - S))‖ := norm_add_le _ _
    _ ≤ ‖T - S‖ * ‖ContinuousLinearMap.adjoint T‖ +
        ‖S‖ * ‖ContinuousLinearMap.adjoint (T - S)‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = ‖T - S‖ * (‖T‖ + ‖S‖) := by
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      ring

/-- The two moving blocks of a normalized tangent kernel.  The constant
output-bias block is omitted because it cancels in differences. -/
def normalizedTwoBlockCovariance (n : ℕ) (A : E →L[ℝ] G)
    (H : F →L[ℝ] G) : G →L[ℝ] G :=
  (1 / (n : ℝ)) •
    (A.comp (ContinuousLinearMap.adjoint A) +
      H.comp (ContinuousLinearMap.adjoint H))

/-- Manuscript-scale transport from amplitude synthesis and hidden-response
synthesis bounds.  `s²=n` is the dimension normalization (`s=√n`); the
specified upper bounds are precisely those established blockwise in the TeX.
No smallness assumption on `d` or `u` is needed. -/
theorem norm_normalizedTwoBlockCovariance_sub_le
    (n : ℕ) (hn : 0 < n) (s d u L : ℝ)
    (hs_nonneg : 0 ≤ s) (hs_sq : s ^ 2 = n)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (_hL : 0 ≤ L)
    (A A₁ : E →L[ℝ] G) (H H₁ : F →L[ℝ] G)
    (hA : ‖A‖ ≤ 2 * s) (hA₁ : ‖A₁‖ ≤ 2 * s)
    (hAdiff : ‖A - A₁‖ ≤ 2 * s * d)
    (hH : ‖H‖ ≤ 2 * s * (L + u))
    (hH₁ : ‖H₁‖ ≤ 2 * s * L)
    (hHdiff : ‖H - H₁‖ ≤ 2 * s * u) :
    ‖normalizedTwoBlockCovariance n A H -
        normalizedTwoBlockCovariance n A₁ H₁‖ ≤
      8 * d + 4 * u * (2 * L + u) := by
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs_nonneg with hs_zero | hs_pos
    · rw [← hs_zero] at hs_sq
      norm_num at hs_sq
      linarith
    · exact hs_pos
  have hnormA := norm_self_comp_adjoint_sub_le A A₁
  have hnormH := norm_self_comp_adjoint_sub_le H H₁
  have hAterm :
      ‖A.comp (ContinuousLinearMap.adjoint A) -
          A₁.comp (ContinuousLinearMap.adjoint A₁)‖ ≤ 8 * (n : ℝ) * d := by
    calc
      _ ≤ ‖A - A₁‖ * (‖A‖ + ‖A₁‖) := hnormA
      _ ≤ (2 * s * d) * (2 * s + 2 * s) := by gcongr
      _ = 8 * (n : ℝ) * d := by rw [← hs_sq]; ring
  have hHterm :
      ‖H.comp (ContinuousLinearMap.adjoint H) -
          H₁.comp (ContinuousLinearMap.adjoint H₁)‖ ≤
        4 * (n : ℝ) * u * (2 * L + u) := by
    calc
      _ ≤ ‖H - H₁‖ * (‖H‖ + ‖H₁‖) := hnormH
      _ ≤ (2 * s * u) * (2 * s * (L + u) + 2 * s * L) := by gcongr
      _ = 4 * (n : ℝ) * u * (2 * L + u) := by rw [← hs_sq]; ring
  have hfactor :
      normalizedTwoBlockCovariance n A H -
          normalizedTwoBlockCovariance n A₁ H₁ =
        (1 / (n : ℝ)) •
          ((A.comp (ContinuousLinearMap.adjoint A) -
              A₁.comp (ContinuousLinearMap.adjoint A₁)) +
            (H.comp (ContinuousLinearMap.adjoint H) -
              H₁.comp (ContinuousLinearMap.adjoint H₁))) := by
    simp only [normalizedTwoBlockCovariance, ← smul_sub]
    congr 1
    abel
  rw [hfactor, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hnReal)]
  calc
    (1 / (n : ℝ)) * ‖_ + _‖ ≤
        (1 / (n : ℝ)) *
          (‖A.comp (ContinuousLinearMap.adjoint A) -
              A₁.comp (ContinuousLinearMap.adjoint A₁)‖ +
            ‖H.comp (ContinuousLinearMap.adjoint H) -
              H₁.comp (ContinuousLinearMap.adjoint H₁)‖) := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (1 / (n : ℝ)) *
        (8 * (n : ℝ) * d + 4 * (n : ℝ) * u * (2 * L + u)) := by
          gcongr
    _ = 8 * d + 4 * u * (2 * L + u) := by field_simp

#print axioms normalizedTangentKernel_eq_block_gram
#print axioms norm_self_comp_adjoint_sub_le
#print axioms norm_normalizedTwoBlockCovariance_sub_le

end

end MMNNTrain
