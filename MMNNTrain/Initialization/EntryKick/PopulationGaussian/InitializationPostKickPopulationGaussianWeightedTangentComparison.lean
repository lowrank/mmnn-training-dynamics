import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceTangentComparison

/-!
# Gaussian-weighted tangent comparison

The unweighted Lipschitz estimate for `exp (-t)` is insufficient after local
integration.  Under the manuscript's relative Taylor condition, every point
between the nonlinear and tangent exponents stays at least half of the
tangent exponent.  This retains a broader Gaussian factor in the error.
-/

namespace MMNNTrain

/-- A first radial Gaussian weight is absorbed with an explicit square-root
scale. This is the scalar derivative bound behind the sharp kernel error. -/
theorem nonneg_mul_exp_neg_sq_le_inv_sqrt
    {a t : ℝ} (ha : 0 < a) (_ht : 0 ≤ t) :
    t * Real.exp (-a * t ^ 2) ≤ (Real.sqrt a)⁻¹ := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hlin : Real.sqrt a * t ≤ Real.exp (a * t ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt a * t - 1), Real.add_one_le_exp (a * t ^ 2)]
  have h := mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg (-a * t ^ 2))
  rw [← Real.exp_add, show a * t ^ 2 + -a * t ^ 2 = 0 by ring, Real.exp_zero] at h
  rw [← one_div]
  apply (le_div_iff₀ hs).mpr
  simpa only [one_div, mul_assoc, mul_comm, mul_left_comm] using h

#print axioms nonneg_mul_exp_neg_sq_le_inv_sqrt

/-- The radial Gaussian derivative keeps a Gaussian weight whenever both
radii stay above `b`. Its coefficient is independent of an upper radius. -/
theorem abs_radialGaussian_sub_le_weighted
    {a b s t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hs : b ≤ s) (ht : b ≤ t) :
    |Real.exp (-a * s ^ 2) - Real.exp (-a * t ^ 2)| ≤
      (2 * a * (Real.sqrt (a / 2))⁻¹) * Real.exp (-(a / 2) * b ^ 2) * |s - t| := by
  let f (u : ℝ) := Real.exp (-a * u ^ 2)
  let f' (u : ℝ) := Real.exp (-a * u ^ 2) * (-a * (2 * u))
  have hd (u : ℝ) : HasDerivAt f (f' u) u := by
    simpa [f, f'] using (((hasDerivAt_id u).pow 2).const_mul (-a)).exp
  have hbound (u : ℝ) (hu : u ∈ Set.Ici b) :
      ‖f' u‖ ≤ (2 * a * (Real.sqrt (a / 2))⁻¹) *
        Real.exp (-(a / 2) * b ^ 2) := by
    have hu0 : 0 ≤ u := hb.trans hu
    have hweight := nonneg_mul_exp_neg_sq_le_inv_sqrt (half_pos ha) hu0
    have hdecay : Real.exp (-(a / 2) * u ^ 2) ≤
        Real.exp (-(a / 2) * b ^ 2) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hb hu 2) (by linarith)
    calc
      ‖f' u‖ = 2 * a * (u * Real.exp (-(a / 2) * u ^ 2)) *
          Real.exp (-(a / 2) * u ^ 2) := by
        dsimp [f']
        rw [abs_mul, abs_of_pos (Real.exp_pos _),
          abs_mul, abs_neg, abs_of_pos ha, abs_of_nonneg (by positivity : 0 ≤ 2 * u)]
        have hexp : Real.exp (-a * u ^ 2) =
            Real.exp (-(a / 2) * u ^ 2) * Real.exp (-(a / 2) * u ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      _ ≤ (2 * a * (Real.sqrt (a / 2))⁻¹) *
          Real.exp (-(a / 2) * b ^ 2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hweight (by positivity)) hdecay
          (Real.exp_nonneg _) (by positivity)
  have h := (convex_Ici b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hd u).hasDerivWithinAt) hbound ht hs
  simpa only [f, Real.norm_eq_abs] using h

#print axioms abs_radialGaussian_sub_le_weighted

/-- A relative vector remainder keeps a Gaussian weight while charging
only the remainder norm, not the tangent size or the local window radius. -/
theorem abs_normGaussian_sub_le_weighted
    {E : Type*} [NormedAddCommGroup E] {a : ℝ} (ha : 0 < a) (v w : E)
    (hrelative : ‖v - w‖ ≤ ‖w‖ / 2) :
    |Real.exp (-a * ‖v‖ ^ 2) - Real.exp (-a * ‖w‖ ^ 2)| ≤
      (2 * a * (Real.sqrt (a / 2))⁻¹) * Real.exp (-(a / 8) * ‖w‖ ^ 2) * ‖v - w‖ := by
  have hnorm := abs_norm_sub_norm_le v w
  have hdiff := hnorm.trans hrelative
  have hv : ‖w‖ / 2 ≤ ‖v‖ := by
    have h := neg_le_of_abs_le hdiff
    linarith
  have h := abs_radialGaussian_sub_le_weighted ha (by positivity) hv
    (show ‖w‖ / 2 ≤ ‖w‖ by linarith [norm_nonneg w])
  rw [show -(a / 2) * (‖w‖ / 2) ^ 2 = -(a / 8) * ‖w‖ ^ 2 by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

#print axioms abs_normGaussian_sub_le_weighted

noncomputable section

/-- The sharp radial estimate applied to a literal hidden chord. The error
coefficient contains neither the tangent upper bound nor the window size. -/
theorem abs_postKickGaussianKernel_sub_tangent_le_of_vectorRemainder
    {r : ℕ} (hr : r ≠ 0) (Theta : ℝ → Fin r → ℝ)
    (tangent : EuclideanSpace ℝ (Fin r)) (scale x u error : ℝ)
    (hremainder : ‖WithLp.toLp 2 (fun i ↦ Theta (x + u / scale) i - Theta x i) -
        (u / scale) • tangent‖ ≤ error)
    (hrelative : error ≤ |u / scale| * ‖tangent‖ / 2) :
    let a := 1 / (6 * (r : ℝ))
    |2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) -
        postKickPopulationTangentGaussianKernel scale tangent u| ≤
      (2 * a * (Real.sqrt (a / 2))⁻¹) *
        Real.exp (-(a / 8) * (u / scale) ^ 2 * ‖tangent‖ ^ 2) * error := by
  dsimp only
  let v := WithLp.toLp 2 (fun i ↦ Theta (x + u / scale) i - Theta x i)
  let w := (u / scale) • tangent
  let a : ℝ := 1 / (6 * (r : ℝ))
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have ha : 0 < a := by dsimp [a]; positivity
  have hw : ‖w‖ = |u / scale| * ‖tangent‖ := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs]
  have hrel : ‖v - w‖ ≤ ‖w‖ / 2 := by rw [hw]; exact hremainder.trans hrelative
  have h := (abs_normGaussian_sub_le_weighted ha v w hrel).trans
    (mul_le_mul_of_nonneg_left hremainder (by positivity))
  have hv2 : ‖v‖ ^ 2 = postKickHiddenCurveChordSq r Theta x (x + u / scale) := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold postKickHiddenCurveChordSq
    apply Finset.sum_congr rfl
    intro i _
    change ‖Theta (x + u / scale) i - Theta x i‖ ^ 2 =
      (Theta x i - Theta (x + u / scale) i) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have hw2 : ‖w‖ ^ 2 = (u / scale) ^ 2 * ‖tangent‖ ^ 2 := by
    rw [hw, mul_pow, sq_abs]
  rw [hv2, hw2] at h
  have hcov : 2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) =
      Real.exp (-a * postKickHiddenCurveChordSq r Theta x (x + u / scale)) := by
    unfold postKickPopulationGaussianCovarianceKernel
    have heq : -(postKickHiddenCurveChordSq r Theta x (x + u / scale) / (6 * (r : ℝ))) =
        -a * postKickHiddenCurveChordSq r Theta x (x + u / scale) := by dsimp [a]; ring
    rw [heq]
    ring
  have htan : postKickPopulationTangentGaussianKernel scale tangent u =
      Real.exp (-a * ((u / scale) ^ 2 * ‖tangent‖ ^ 2)) := by
    unfold postKickPopulationTangentGaussianKernel
    congr 1
    dsimp [a]
    ring
  rw [hcov, htan]
  simpa only [a, mul_assoc] using h

#print axioms abs_postKickGaussianKernel_sub_tangent_le_of_vectorRemainder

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
