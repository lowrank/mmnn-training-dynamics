import MMNNTrain.InitializationPostKickPopulationGaussianCovarianceTangentComparison

/-!
# Gaussian-weighted tangent comparison

The unweighted Lipschitz estimate for `exp (-t)` is insufficient after local
integration.  Under the manuscript's relative Taylor condition, every point
between the nonlinear and tangent exponents stays at least half of the
tangent exponent.  This retains a broader Gaussian factor in the error.
-/

namespace MMNNTrain

noncomputable section

/-- If `a` is within `b/2` of `b`, the exponential difference retains the
Gaussian weight `exp (-b/2)`. -/
theorem abs_exp_neg_sub_exp_neg_le_mul_exp_neg_half
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hrel : |a - b| ≤ b / 2) :
    |Real.exp (-a) - Real.exp (-b)| ≤
      |a - b| * Real.exp (-(b / 2)) := by
  have habLower : b / 2 ≤ a := by
    have := (neg_le_of_abs_le hrel)
    linarith
  rcases le_total a b with hab | hba
  · have hleft : |Real.exp (-a) - Real.exp (-b)| =
        Real.exp (-a) - Real.exp (-b) :=
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)))
    have hright : |a - b| = b - a := by
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    rw [hleft, hright]
    calc
      Real.exp (-a) - Real.exp (-b) =
          Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
        rw [show -b = -a + -(b - a) by ring, Real.exp_add]
        ring
      _ ≤ Real.exp (-a) * (b - a) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        linarith [Real.one_sub_le_exp_neg (b - a)]
      _ = (b - a) * Real.exp (-a) := by ring
      _ ≤ (b - a) * Real.exp (-(b / 2)) := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg habLower)) (sub_nonneg.mpr hab)
  · have hleft : |Real.exp (-a) - Real.exp (-b)| =
        Real.exp (-b) - Real.exp (-a) := by
      rw [abs_sub_comm, abs_of_nonneg
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba)))]
    have hright : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr hba)
    rw [hleft, hright]
    calc
      Real.exp (-b) - Real.exp (-a) =
          Real.exp (-b) * (1 - Real.exp (-(a - b))) := by
        rw [show -a = -b + -(a - b) by ring, Real.exp_add]
        ring
      _ ≤ Real.exp (-b) * (a - b) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        linarith [Real.one_sub_le_exp_neg (a - b)]
      _ = (a - b) * Real.exp (-b) := by ring
      _ ≤ (a - b) * Real.exp (-(b / 2)) := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (sub_nonneg.mpr hba)

/-- A relative chord-square error yields the weighted nonlinear-versus-
tangent Gaussian comparison used by the local parametrix integral. -/
theorem abs_postKickGaussianKernel_sub_tangentKernel_le_weighted_of_chordSq
    {r : ℕ} (hr : r ≠ 0) (scale : ℝ) (hscale : scale ≠ 0)
    (Theta : ℝ → Fin r → ℝ) (tangent : EuclideanSpace ℝ (Fin r))
    (x u error : ℝ) (herrorNonneg : 0 ≤ error)
    (herror : |postKickHiddenCurveChordSq r Theta x (x + u / scale) -
      (u / scale) ^ 2 * ‖tangent‖ ^ 2| ≤ error)
    (hrelative : error ≤ ((u / scale) ^ 2 * ‖tangent‖ ^ 2) / 2) :
    |2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) -
        postKickPopulationTangentGaussianKernel scale tangent u| ≤
      (error / (6 * (r : ℝ))) *
        Real.exp (-((‖tangent‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)) * u ^ 2)) := by
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hrReal : (r : ℝ) ≠ 0 := ne_of_gt hrPos
  unfold postKickPopulationGaussianCovarianceKernel
    postKickPopulationTangentGaussianKernel
  rw [show 2 * (Real.exp
      (-(postKickHiddenCurveChordSq r Theta x (x + u / scale) / (6 * (r : ℝ)))) / 2) =
      Real.exp (-(postKickHiddenCurveChordSq r Theta x (x + u / scale) /
        (6 * (r : ℝ)))) by ring]
  let a := postKickHiddenCurveChordSq r Theta x (x + u / scale) / (6 * (r : ℝ))
  let b := ((u / scale) ^ 2 * ‖tangent‖ ^ 2) / (6 * (r : ℝ))
  have ha : 0 ≤ a := by
    dsimp only [a]
    exact div_nonneg (postKickHiddenCurveChordSq_nonneg _ _ _ _) (by positivity)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hab : |a - b| ≤ error / (6 * (r : ℝ)) := by
    dsimp only [a, b]
    rw [show postKickHiddenCurveChordSq r Theta x (x + u / scale) / (6 * (r : ℝ)) -
        (u / scale) ^ 2 * ‖tangent‖ ^ 2 / (6 * (r : ℝ)) =
      (postKickHiddenCurveChordSq r Theta x (x + u / scale) -
        (u / scale) ^ 2 * ‖tangent‖ ^ 2) / (6 * (r : ℝ)) by ring,
      abs_div, abs_of_pos (mul_pos (by norm_num) hrPos)]
    exact div_le_div_of_nonneg_right herror (by positivity)
  have herel : error / (6 * (r : ℝ)) ≤ b / 2 := by
    dsimp only [b]
    calc
      error / (6 * (r : ℝ)) ≤
          (((u / scale) ^ 2 * ‖tangent‖ ^ 2) / 2) / (6 * (r : ℝ)) :=
        div_le_div_of_nonneg_right hrelative (by positivity)
      _ = (((u / scale) ^ 2 * ‖tangent‖ ^ 2) / (6 * (r : ℝ))) / 2 := by ring
  have hweighted := abs_exp_neg_sub_exp_neg_le_mul_exp_neg_half
    ha hb (hab.trans herel)
  calc
    |Real.exp (-(postKickHiddenCurveChordSq r Theta x (x + u / scale) /
          (6 * (r : ℝ)))) -
        Real.exp (-(‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) * u ^ 2)| ≤
        |a - b| * Real.exp (-(b / 2)) := by
      convert hweighted using 1 <;> dsimp only [a, b] <;>
        field_simp [hscale, hrReal] <;> ring
    _ ≤ (error / (6 * (r : ℝ))) * Real.exp (-(b / 2)) := by
      gcongr
    _ = (error / (6 * (r : ℝ))) *
        Real.exp (-((‖tangent‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)) * u ^ 2)) := by
      congr 2
      dsimp only [b]
      field_simp [hscale, hrReal]
      ring

end

end MMNNTrain
