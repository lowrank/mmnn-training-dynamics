import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceLocalMass

/-!
# Gaussian moments and tails for the post-kick population parametrix

The local parametrix needs only a small collection of one-dimensional Gaussian
integrals.  The zeroth moment is exact.  The first and second weighted moments are
dominated by the broader Gaussian with coefficient `a / 2`, and the same comparison
retains an explicit exponential factor outside `|u| < U`.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The exact full-line Gaussian mass. -/
theorem integral_exp_neg_mul_sq_eq_sqrt (a : ℝ) :
    (∫ u : ℝ, Real.exp (-a * u ^ 2)) = Real.sqrt (Real.pi / a) := by
  exact integral_gaussian a

/-- A quadratic weight is absorbed by replacing `a` with `a / 2`. -/
theorem sq_mul_exp_neg_mul_sq_le_halfGaussian
    {a : ℝ} (ha : 0 < a) (u : ℝ) :
    u ^ 2 * Real.exp (-a * u ^ 2) ≤
      (2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
  have hy : 0 ≤ (a / 2) * u ^ 2 := mul_nonneg (by positivity) (sq_nonneg u)
  have hlin : (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
  have hscale : 0 ≤ 2 / a := by positivity
  calc
    u ^ 2 * Real.exp (-a * u ^ 2) =
        (2 / a) * ((a / 2) * u ^ 2) * Real.exp (-a * u ^ 2) := by
      field_simp [ne_of_gt ha]
    _ ≤ (2 / a) * Real.exp ((a / 2) * u ^ 2) * Real.exp (-a * u ^ 2) := by
      gcongr
    _ = (2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Integrability of the second absolute Gaussian moment. -/
theorem integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-a * u ^ 2)) := by
  apply Integrable.mono'
    ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul (2 / a))
  · fun_prop
  · filter_upwards with u
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact sq_mul_exp_neg_mul_sq_le_halfGaussian ha u

/-- A usable upper bound for the full second Gaussian moment. -/
theorem integral_sq_mul_exp_neg_mul_sq_le
    {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, u ^ 2 * Real.exp (-a * u ^ 2)) ≤
      (2 / a) * Real.sqrt (Real.pi / (a / 2)) := by
  calc
    (∫ u : ℝ, u ^ 2 * Real.exp (-a * u ^ 2)) ≤
        ∫ u : ℝ, (2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
      apply integral_mono
      · exact integrable_sq_mul_exp_neg_mul_sq ha
      · exact (integrable_exp_neg_mul_sq (half_pos ha)).const_mul (2 / a)
      · intro u
        exact sq_mul_exp_neg_mul_sq_le_halfGaussian ha u
    _ = (2 / a) * Real.sqrt (Real.pi / (a / 2)) := by
      rw [integral_const_mul, integral_gaussian]

/-- The elementary first absolute moment is controlled by the zeroth and second
moments. -/
theorem abs_mul_exp_neg_mul_sq_le_zero_add_second
    {a : ℝ} (u : ℝ) :
    |u| * Real.exp (-a * u ^ 2) ≤
      Real.exp (-a * u ^ 2) + u ^ 2 * Real.exp (-a * u ^ 2) := by
  have hu : |u| ≤ 1 + u ^ 2 := by
    nlinarith [sq_nonneg (|u| - 1 / 2), sq_abs u]
  calc
    |u| * Real.exp (-a * u ^ 2) ≤
        (1 + u ^ 2) * Real.exp (-a * u ^ 2) := by gcongr
    _ = Real.exp (-a * u ^ 2) + u ^ 2 * Real.exp (-a * u ^ 2) := by ring

theorem integrable_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ |u| * Real.exp (-a * u ^ 2)) := by
  apply Integrable.mono'
    ((integrable_exp_neg_mul_sq ha).add (integrable_sq_mul_exp_neg_mul_sq ha))
  · fun_prop
  · filter_upwards with u
    rw [Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    exact abs_mul_exp_neg_mul_sq_le_zero_add_second u

/-- A convenient upper bound for the first absolute Gaussian moment. -/
theorem integral_abs_mul_exp_neg_mul_sq_le
    {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, |u| * Real.exp (-a * u ^ 2)) ≤
      Real.sqrt (Real.pi / a) +
        (2 / a) * Real.sqrt (Real.pi / (a / 2)) := by
  calc
    (∫ u : ℝ, |u| * Real.exp (-a * u ^ 2)) ≤
        ∫ u : ℝ, Real.exp (-a * u ^ 2) +
          u ^ 2 * Real.exp (-a * u ^ 2) := by
      apply integral_mono
      · exact integrable_abs_mul_exp_neg_mul_sq ha
      · exact (integrable_exp_neg_mul_sq ha).add
          (integrable_sq_mul_exp_neg_mul_sq ha)
      · intro u
        exact abs_mul_exp_neg_mul_sq_le_zero_add_second u
    _ = (∫ u : ℝ, Real.exp (-a * u ^ 2)) +
        ∫ u : ℝ, u ^ 2 * Real.exp (-a * u ^ 2) := by
      rw [integral_add (integrable_exp_neg_mul_sq ha)
        (integrable_sq_mul_exp_neg_mul_sq ha)]
    _ ≤ Real.sqrt (Real.pi / a) +
        (2 / a) * Real.sqrt (Real.pi / (a / 2)) := by
      rw [integral_gaussian]
      gcongr
      exact integral_sq_mul_exp_neg_mul_sq_le ha

/-- A cubic absolute weight is reduced to the first moment of the broader
Gaussian with coefficient `a / 2`. -/
theorem abs_pow_three_mul_exp_neg_mul_sq_le_halfGaussian
    {a : ℝ} (ha : 0 < a) (u : ℝ) :
    |u| ^ 3 * Real.exp (-a * u ^ 2) ≤
      (2 / a) * (|u| * Real.exp (-(a / 2) * u ^ 2)) := by
  have hsecond := sq_mul_exp_neg_mul_sq_le_halfGaussian ha u
  calc
    |u| ^ 3 * Real.exp (-a * u ^ 2) =
        |u| * (u ^ 2 * Real.exp (-a * u ^ 2)) := by
      rw [pow_succ, sq_abs]
      ring
    _ ≤ |u| * ((2 / a) * Real.exp (-(a / 2) * u ^ 2)) := by
      gcongr
    _ = (2 / a) * (|u| * Real.exp (-(a / 2) * u ^ 2)) := by ring

/-- Integrability of the third absolute Gaussian moment.  In particular,
`Integrable.integrableOn` discharges the local-error hypothesis on every
restricted source window. -/
theorem integrable_abs_pow_three_mul_exp_neg_mul_sq
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ |u| ^ 3 * Real.exp (-a * u ^ 2)) := by
  apply Integrable.mono'
    ((integrable_abs_mul_exp_neg_mul_sq (half_pos ha)).const_mul (2 / a))
  · fun_prop
  · filter_upwards with u
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _)
        (Real.exp_pos _).le)]
    exact abs_pow_three_mul_exp_neg_mul_sq_le_halfGaussian ha u

/-- Full-line upper bound for the third absolute Gaussian moment. -/
theorem integral_abs_pow_three_mul_exp_neg_mul_sq_le
    {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, |u| ^ 3 * Real.exp (-a * u ^ 2)) ≤
      (2 / a) * (Real.sqrt (Real.pi / (a / 2)) +
        (4 / a) * Real.sqrt (Real.pi / (a / 4))) := by
  calc
    (∫ u : ℝ, |u| ^ 3 * Real.exp (-a * u ^ 2)) ≤
        ∫ u : ℝ, (2 / a) *
          (|u| * Real.exp (-(a / 2) * u ^ 2)) := by
      apply integral_mono
      · exact integrable_abs_pow_three_mul_exp_neg_mul_sq ha
      · exact (integrable_abs_mul_exp_neg_mul_sq (half_pos ha)).const_mul (2 / a)
      · intro u
        exact abs_pow_three_mul_exp_neg_mul_sq_le_halfGaussian ha u
    _ = (2 / a) *
        (∫ u : ℝ, |u| * Real.exp (-(a / 2) * u ^ 2)) := by
      rw [integral_const_mul]
    _ ≤ (2 / a) * (Real.sqrt (Real.pi / (a / 2)) +
        (4 / a) * Real.sqrt (Real.pi / (a / 4))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hcoeff : 2 / (a / 2) = 4 / a := by
        field_simp [ne_of_gt ha]
        norm_num
      have hquarter : (a / 2) / 2 = a / 4 := by ring
      simpa only [hcoeff, hquarter] using
        integral_abs_mul_exp_neg_mul_sq_le (half_pos ha)

/-- The two-sided complement of the local window `|u| < U`. -/
def gaussianTwoSidedTailSet (U : ℝ) : Set ℝ :=
  {u | U ≤ |u|}

theorem measurableSet_gaussianTwoSidedTailSet (U : ℝ) :
    MeasurableSet (gaussianTwoSidedTailSet U) := by
  exact measurableSet_le measurable_const (continuous_abs.comp continuous_id).measurable

/-- Pointwise Gaussian splitting on the two-sided tail. -/
theorem exp_neg_mul_sq_le_tailFactor
    {a U u : ℝ} (ha : 0 ≤ a) (hU : 0 ≤ U)
    (hu : u ∈ gaussianTwoSidedTailSet U) :
    Real.exp (-a * u ^ 2) ≤
      Real.exp (-(a / 2) * U ^ 2) * Real.exp (-(a / 2) * u ^ 2) := by
  have hsq : U ^ 2 ≤ u ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hU hu 2
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Exponentially small two-sided Gaussian tail, in the form directly used by
the local population-parametrix integration. -/
theorem integral_gaussianTwoSidedTailSet_le
    {a U : ℝ} (ha : 0 < a) (hU : 0 ≤ U) :
    (∫ u in gaussianTwoSidedTailSet U, Real.exp (-a * u ^ 2)) ≤
      Real.exp (-(a / 2) * U ^ 2) *
        Real.sqrt (Real.pi / (a / 2)) := by
  let C := Real.exp (-(a / 2) * U ^ 2)
  let g : ℝ → ℝ := fun u ↦ C * Real.exp (-(a / 2) * u ^ 2)
  have hg : Integrable g :=
    (integrable_exp_neg_mul_sq (half_pos ha)).const_mul C
  calc
    (∫ u in gaussianTwoSidedTailSet U, Real.exp (-a * u ^ 2)) ≤
        ∫ u in gaussianTwoSidedTailSet U, g u := by
      apply integral_mono_ae
      · exact (integrable_exp_neg_mul_sq ha).integrableOn
      · exact hg.integrableOn
      · filter_upwards
          [ae_restrict_mem (measurableSet_gaussianTwoSidedTailSet U)] with u hu
        exact exp_neg_mul_sq_le_tailFactor ha.le hU hu
    _ ≤ ∫ u : ℝ, g u := by
      exact integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hg
    _ = Real.exp (-(a / 2) * U ^ 2) *
        Real.sqrt (Real.pi / (a / 2)) := by
      dsimp only [g, C]
      rw [integral_const_mul, integral_gaussian]

end

end MMNNTrain
