import MMNNTrain.Model.Operators.PositiveRidgeLowFilterContraction

/-!
# Coercivity from a small fixed low residual and moving-operator drift

The rational filter is fixed at the entry operator.  A small filtered
residual and a small perturbation of that operator force a definite
quadratic response from the moving operator, without a hard spectral
projection or an eigenbasis.
-/

namespace MMNNTrain

noncomputable section

/-- The fixed rational low filter gives manuscript-scale coercivity for a
nearby operator.  The elementary `1/8` margins leave more than half of the
entry ridge after the perturbation is charged. -/
theorem positiveRidgeLowFilter_moving_coercive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K₀ K : E →L[ℝ] E) (hself : IsSelfAdjoint K₀)
    (hpositive : ∀ f : E, 0 ≤ inner ℝ (K₀ f) f)
    {mu : ℝ} (hmu : 0 < mu)
    (hmove : ‖K - K₀‖ ≤ mu / 8)
    (f : E)
    (hlow : ‖positiveRidgeLowFilter K₀ hpositive hmu f‖ ≤ ‖f‖ / 8) :
    mu / 2 * ‖f‖ ^ 2 ≤ inner ℝ (K f) f := by
  have hentry := positiveRidgeLowFilter_relative_complement_coercive
    K₀ hself hpositive hmu (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : (1 : ℝ) / 8 ≤ 1) f
    (by simpa [div_eq_mul_inv, mul_comm] using hlow)
  have hdiff : inner ℝ ((K₀ - K) f) f ≤ mu / 8 * ‖f‖ ^ 2 := by
    calc
      inner ℝ ((K₀ - K) f) f ≤ ‖(K₀ - K) f‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ ‖K₀ - K‖ * ‖f‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_right ((K₀ - K).le_opNorm f) (norm_nonneg f)
      _ ≤ (mu / 8) * ‖f‖ ^ 2 := by
        rw [norm_sub_rev]
        nlinarith [hmove, norm_nonneg f, sq_nonneg (‖f‖)]
  have hdecomp : inner ℝ (K₀ f) f = inner ℝ (K f) f + inner ℝ ((K₀ - K) f) f := by
    rw [sub_apply, inner_sub_left]
    ring
  rw [hdecomp] at hentry
  nlinarith [sq_nonneg (‖f‖)]

#print axioms positiveRidgeLowFilter_moving_coercive

end

end MMNNTrain
