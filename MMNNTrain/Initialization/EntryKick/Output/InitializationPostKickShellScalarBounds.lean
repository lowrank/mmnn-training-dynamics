import MMNNTrain.Dynamics.Descent.ManuscriptScalarCandidate

/-!
# Scalar bounds for the post-kick shell

The first-kick shell proof repeatedly combines an initialized envelope `s`
with a kick of size between `Lambda / s` and `Lambda * s`.  This file isolates
the elementary consequences of the manuscript dominance assumption
`8 * s ^ 2 <= Lambda`.  Keeping these inequalities separate makes the later
point, chord, separation, and derivative arguments purely geometric.
-/

namespace MMNNTrain

/-- A lower kick of size `Lambda / s` dominates one initialized envelope. -/
theorem shellScale_div_sq_le_kick_sub_old
    {Lambda s kick old : Real} (hs : 2 <= s) (hLambda : 8 * s ^ 2 <= Lambda)
    (hkick : Lambda / s <= kick) (hold : old <= s) :
    Lambda / s ^ 2 <= kick - old := by
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hs2pos : 0 < s ^ 2 := sq_pos_of_pos hspos
  have hLambdaNonneg : 0 <= Lambda := by nlinarith [sq_nonneg s]
  have hcore : Lambda / s ^ 2 <= Lambda / s - s := by
    rw [div_le_iff₀ hs2pos]
    have hsminus : 1 <= s - 1 := by linarith
    have hcubic : s ^ 3 <= 8 * s ^ 2 * (s - 1) := by
      nlinarith [sq_nonneg s]
    have hscaled : 8 * s ^ 2 * (s - 1) <= Lambda * (s - 1) := by
      exact mul_le_mul_of_nonneg_right hLambda (by positivity)
    have hden : s ≠ 0 := ne_of_gt hspos
    field_simp [hden]
    nlinarith [hcubic.trans hscaled]
  linarith

/-- An upper kick of size `Lambda * s` plus one initialized envelope stays
below the enlarged shell scale `Lambda * s ^ 2`. -/
theorem kick_add_old_le_shellScale_mul_sq
    {Lambda s kick old : Real} (hs : 2 <= s) (hLambda : 8 * s ^ 2 <= Lambda)
    (hkick : kick <= Lambda * s) (hold : old <= s) :
    kick + old <= Lambda * s ^ 2 := by
  have hLambdaNonneg : 0 <= Lambda := by nlinarith [sq_nonneg s]
  have hcore : Lambda * s + s <= Lambda * s ^ 2 := by
    have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs
    have hunit : 1 <= Lambda * (s - 1) := by
      nlinarith [sq_nonneg s]
    nlinarith
  linarith

/-- The point kick also dominates two initialized envelopes, giving the
old--new separation scale used in the renewal argument. -/
theorem shellScale_half_div_sq_le_kick_sub_two_old
    {Lambda s kick oldLeft oldRight : Real} (hs : 2 <= s)
    (hLambda : 8 * s ^ 2 <= Lambda) (hkick : Lambda / s <= kick)
    (holdLeft : oldLeft <= s) (holdRight : oldRight <= s) :
    Lambda / (2 * s ^ 2) <= kick - oldLeft - oldRight := by
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hdenpos : 0 < 2 * s ^ 2 := by positivity
  have hcore : Lambda / (2 * s ^ 2) <= Lambda / s - 2 * s := by
    rw [div_le_iff₀ hdenpos]
    have hsnz : s ≠ 0 := ne_of_gt hspos
    field_simp [hsnz]
    nlinarith [sq_nonneg s]
  linarith

/-- The initialized derivative contribution and a kick derivative of size
`s` fit inside the order-two shell envelope. -/
theorem shellDerivative_normalized_le_sq
    {Lambda s initialized kick : Real} (hs : 2 <= s)
    (hLambda : 8 * s ^ 2 <= Lambda) (hinitialized : initialized <= s / Lambda)
    (hkick : kick <= s) :
    initialized + kick <= s ^ 2 := by
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hLambdaPos : 0 < Lambda := lt_of_lt_of_le (by positivity : 0 < 8 * s ^ 2) hLambda
  have hfrac : s / Lambda <= 1 := by
    rw [div_le_one hLambdaPos]
    nlinarith [sq_nonneg s]
  nlinarith [sq_nonneg (s - 1)]

end MMNNTrain
