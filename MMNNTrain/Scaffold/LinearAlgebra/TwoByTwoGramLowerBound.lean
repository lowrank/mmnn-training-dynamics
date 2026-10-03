import Mathlib.Analysis.Matrix.PosDef

/-!
Explicit two-coordinate Gram lower bounds from positive semidefiniteness,
a determinant lower bound, and a trace upper bound.
-/

namespace MMNNTrain

noncomputable section

namespace Matrix

/-- A positive semidefinite real `2 × 2` matrix with determinant at least
`d` and trace at most `T` has quadratic lower bound `d / T`. -/
theorem quadratic_lower_fin_two_of_posSemidef_det_lower_trace_upper
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.PosSemidef) {d T : ℝ}
    (hdet : d ≤ G.det) (htrace : G 0 0 + G 1 1 ≤ T) (hT : 0 < T)
    (a : Fin 2 → ℝ) :
    (d / T) * (a 0 ^ 2 + a 1 ^ 2) ≤ dotProduct a (G.mulVec a) := by
  have hsymm : G 1 0 = G 0 1 := by
    simpa using congrFun (congrFun hG.isHermitian.eq 0) 1
  have hquadratic_nonneg : 0 ≤ dotProduct a (G.mulVec a) := by
    simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg a
  have hdet_trace : G.det * (a 0 ^ 2 + a 1 ^ 2) ≤
      (G 0 0 + G 1 1) * dotProduct a (G.mulVec a) := by
    have hsquares : 0 ≤
        (G 0 0 * a 0 + G 0 1 * a 1) ^ 2 +
          (G 0 1 * a 0 + G 1 1 * a 1) ^ 2 := by positivity
    have hidentity :
        (G 0 0 + G 1 1) * dotProduct a (G.mulVec a) -
            G.det * (a 0 ^ 2 + a 1 ^ 2) =
          (G 0 0 * a 0 + G 0 1 * a 1) ^ 2 +
            (G 0 1 * a 0 + G 1 1 * a 1) ^ 2 := by
      rw [Matrix.det_fin_two]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [hsymm]
      ring
    linarith
  have hdet_scaled : d * (a 0 ^ 2 + a 1 ^ 2) ≤
      G.det * (a 0 ^ 2 + a 1 ^ 2) :=
    mul_le_mul_of_nonneg_right hdet (by positivity)
  have htrace_scaled : (G 0 0 + G 1 1) * dotProduct a (G.mulVec a) ≤
      T * dotProduct a (G.mulVec a) :=
    mul_le_mul_of_nonneg_right htrace hquadratic_nonneg
  calc
    (d / T) * (a 0 ^ 2 + a 1 ^ 2) = (d * (a 0 ^ 2 + a 1 ^ 2)) / T := by ring
    _ ≤ dotProduct a (G.mulVec a) := by
      apply (div_le_iff₀ hT).mpr
      convert hdet_scaled.trans (hdet_trace.trans htrace_scaled) using 1; ring

/-- The preceding lower bound in an arbitrary diagonal weight.
The explicit loss is the larger coordinate weight. -/
theorem quadratic_lower_fin_two_weighted_of_posSemidef_det_lower_trace_upper
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.PosSemidef) {d T w : ℝ}
    (hd : 0 ≤ d) (hdet : d ≤ G.det) (htrace : G 0 0 + G 1 1 ≤ T) (hT : 0 < T)
    (a : Fin 2 → ℝ) :
    (d / (T * max 1 w)) * (a 0 ^ 2 + a 1 ^ 2 * w) ≤ dotProduct a (G.mulVec a) := by
  let W : ℝ := max 1 w
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hWone : 1 ≤ W := le_max_left _ _
  have hweighted : a 0 ^ 2 + a 1 ^ 2 * w ≤ W * (a 0 ^ 2 + a 1 ^ 2) := by
    have hfirst : a 0 ^ 2 ≤ W * a 0 ^ 2 := by
      nlinarith [sq_nonneg (a 0)]
    have hsecond : a 1 ^ 2 * w ≤ W * a 1 ^ 2 := by
      calc
        a 1 ^ 2 * w ≤ a 1 ^ 2 * W :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
        _ = W * a 1 ^ 2 := by ring
    nlinarith
  have hscaled : (d / T) * ((a 0 ^ 2 + a 1 ^ 2 * w) / W) ≤
      (d / T) * (a 0 ^ 2 + a 1 ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hd hT.le)
    apply (div_le_iff₀ hW).mpr
    simpa only [mul_comm] using hweighted
  calc
    (d / (T * max 1 w)) * (a 0 ^ 2 + a 1 ^ 2 * w) =
        (d / T) * ((a 0 ^ 2 + a 1 ^ 2 * w) / W) := by
      dsimp [W]
      field_simp
    _ ≤ (d / T) * (a 0 ^ 2 + a 1 ^ 2) := hscaled
    _ ≤ dotProduct a (G.mulVec a) :=
      quadratic_lower_fin_two_of_posSemidef_det_lower_trace_upper
        G hG hdet htrace hT a

end Matrix

end

end MMNNTrain
