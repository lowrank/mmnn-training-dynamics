import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceParametrix

/-!
# Off-diagonal localization of the post-kick population covariance

An explicit lower bound on hidden-curve chords turns the exact population
kernel into a Gaussian in the source separation.  This module isolates that
deterministic implication and the resulting action bound outside a prescribed
diagonal band.  It assumes only the displayed chord inequality, not an opaque
shell predicate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Source points outside the diagonal band of radius `b` around `x`. -/
def postKickPopulationOffDiagonalSet (x b : ℝ) : Set ℝ :=
  {y | b ≤ |x - y|}

theorem measurableSet_postKickPopulationOffDiagonalSet (x b : ℝ) :
    MeasurableSet (postKickPopulationOffDiagonalSet x b) := by
  unfold postKickPopulationOffDiagonalSet
  exact measurableSet_le measurable_const
    ((continuous_const.sub continuous_id).abs.measurable)

/-- A quadratic chord lower bound gives pointwise Gaussian decay in source
distance with the exact manuscript denominator `6 r`. -/
theorem postKickPopulationGaussianCovarianceKernel_le_of_chordSq_lower
    {r : ℕ} (hr : r ≠ 0) (Theta : ℝ → Fin r → ℝ)
    {alpha : ℝ} (_halpha : 0 ≤ alpha) (x y : ℝ)
    (hchord : alpha * (x - y) ^ 2 ≤ postKickHiddenCurveChordSq r Theta x y) :
    postKickPopulationGaussianCovarianceKernel r Theta x y ≤
      Real.exp (-(alpha * (x - y) ^ 2 / (6 * (r : ℝ)))) / 2 := by
  unfold postKickPopulationGaussianCovarianceKernel
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (div_le_div_of_nonneg_right hchord (by positivity))

/-- Outside `|x-y| < b`, the same chord inequality gives a uniform Gaussian
off-diagonal envelope. -/
theorem postKickPopulationGaussianCovarianceKernel_le_offDiagonal
    {r : ℕ} (hr : r ≠ 0) (Theta : ℝ → Fin r → ℝ)
    {alpha b : ℝ} (halpha : 0 ≤ alpha) (hb : 0 ≤ b) (x y : ℝ)
    (hchord : alpha * (x - y) ^ 2 ≤ postKickHiddenCurveChordSq r Theta x y)
    (hfar : y ∈ postKickPopulationOffDiagonalSet x b) :
    postKickPopulationGaussianCovarianceKernel r Theta x y ≤
      Real.exp (-(alpha * b ^ 2 / (6 * (r : ℝ)))) / 2 := by
  change b ≤ |x - y| at hfar
  have hxySq : b ^ 2 ≤ (x - y) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hb hfar 2
  have hscaled : alpha * b ^ 2 ≤ alpha * (x - y) ^ 2 :=
    mul_le_mul_of_nonneg_left hxySq halpha
  have hfirst := postKickPopulationGaussianCovarianceKernel_le_of_chordSq_lower
    hr Theta halpha x y hchord
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  calc
    postKickPopulationGaussianCovarianceKernel r Theta x y ≤
        Real.exp (-(alpha * (x - y) ^ 2 / (6 * (r : ℝ)))) / 2 := hfirst
    _ ≤ Real.exp (-(alpha * b ^ 2 / (6 * (r : ℝ)))) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (div_le_div_of_nonneg_right hscaled (by positivity))

/-- Population covariance action contributed by source points outside the
diagonal band. -/
def postKickPopulationGaussianCovarianceOffDiagonalAction
    (r : ℕ) (Theta : ℝ → Fin r → ℝ) (b : ℝ)
    (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * h y
    ∂normalizedIntervalMeasure.restrict (postKickPopulationOffDiagonalSet x b)

/-- Under a uniform amplitude bound, the off-diagonal action is suppressed by
the explicit Gaussian envelope.  The final factor is the exact normalized
mass of the part of the source interval lying outside the band. -/
theorem abs_postKickPopulationGaussianCovarianceOffDiagonalAction_le
    {r : ℕ} (hr : r ≠ 0) (Theta : ℝ → Fin r → ℝ)
    {alpha b H : ℝ} (halpha : 0 ≤ alpha) (hb : 0 ≤ b) (_hH : 0 ≤ H)
    (x : ℝ)
    (hchord : ∀ y,
      alpha * (x - y) ^ 2 ≤ postKickHiddenCurveChordSq r Theta x y)
    (h : ℝ → ℝ)
    (hh : ∀ᵐ y ∂normalizedIntervalMeasure, |h y| ≤ H) :
    |postKickPopulationGaussianCovarianceOffDiagonalAction r Theta b h x| ≤
      (Real.exp (-(alpha * b ^ 2 / (6 * (r : ℝ)))) / 2 * H) *
        (normalizedIntervalMeasure.restrict
          (postKickPopulationOffDiagonalSet x b)).real Set.univ := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold postKickPopulationGaussianCovarianceOffDiagonalAction
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  have hset := ae_restrict_mem
    (measurableSet_postKickPopulationOffDiagonalSet x b)
    (μ := normalizedIntervalMeasure)
  have hhRestrict :
      ∀ᵐ y ∂normalizedIntervalMeasure.restrict
        (postKickPopulationOffDiagonalSet x b), |h y| ≤ H :=
    hh.filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [hset, hhRestrict] with y hy hhy
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (postKickPopulationGaussianCovarianceKernel_nonneg r Theta x y)]
  calc
    postKickPopulationGaussianCovarianceKernel r Theta x y * |h y| ≤
        (Real.exp (-(alpha * b ^ 2 / (6 * (r : ℝ)))) / 2) * H := by
      exact mul_le_mul
        (postKickPopulationGaussianCovarianceKernel_le_offDiagonal
          hr Theta halpha hb x y (hchord y) hy)
        hhy (abs_nonneg _)
        (by positivity)
    _ = (Real.exp (-(alpha * b ^ 2 / (6 * (r : ℝ)))) / 2 * H) := rfl

/-- The preceding tail estimate specialized to a unit-bounded parametrix
candidate. -/
theorem abs_postKickPopulationGaussianCovarianceOffDiagonalAction_le_unit
    {r : ℕ} (hr : r ≠ 0) (Theta : ℝ → Fin r → ℝ)
    {alpha b : ℝ} (halpha : 0 ≤ alpha) (hb : 0 ≤ b)
    (x : ℝ)
    (hchord : ∀ y,
      alpha * (x - y) ^ 2 ≤ postKickHiddenCurveChordSq r Theta x y)
    (h : ℝ → ℝ)
    (hh : ∀ᵐ y ∂normalizedIntervalMeasure, |h y| ≤ 1) :
    |postKickPopulationGaussianCovarianceOffDiagonalAction r Theta b h x| ≤
      (Real.exp (-(alpha * b ^ 2 / (6 * (r : ℝ)))) / 2) *
        (normalizedIntervalMeasure.restrict
          (postKickPopulationOffDiagonalSet x b)).real Set.univ := by
  simpa only [mul_one] using
    abs_postKickPopulationGaussianCovarianceOffDiagonalAction_le
      hr Theta halpha hb (by norm_num) x hchord h hh

end

end MMNNTrain
