import MMNNTrain.Model.Calculus.PopulationLossLineCalculus
import Mathlib.Analysis.Calculus.Taylor

/-!
One-dimensional Taylor descent for the exact population-loss affine line.
The curvature bound is an explicit hypothesis: this module converts it, and
does not provide it from the MMNN initialization or stopped-region analysis.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- A twice differentiable real line with an upper second-derivative bound
has the standard order-one Taylor upper estimate at time one. -/
theorem taylor_one_upper_of_hasDerivAt_second_le
    (f f' f'' : ℝ → ℝ) (H : ℝ)
    (hfirst : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hsecond : ∀ t : ℝ, HasDerivAt f' (f'' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, f'' t ≤ H) :
    f 1 ≤ f 0 + f' 0 + H / 2 := by
  let interval : Set ℝ := Icc (0 : ℝ) 1
  have hunique : UniqueDiffOn ℝ interval := by
    simpa only [interval] using uniqueDiffOn_Icc_zero_one
  have hderivWithin (t : ℝ) (ht : t ∈ interval) :
      derivWithin f interval t = f' t :=
    (hfirst t).hasDerivWithinAt.derivWithin (hunique t ht)
  have hfirstDerivative (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (derivWithin f interval) (f'' t) t := by
    apply HasDerivAt.congr_of_eventuallyEq (hsecond t)
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    exact hderivWithin u hu
  have hcontDiff : ContDiffOn ℝ 1 f interval := by
    rw [contDiffOn_one_iff_derivWithin hunique]
    constructor
    · intro t _
      exact (hfirst t).differentiableAt.differentiableWithinAt
    · have hcontinuous : ContinuousOn f' interval := fun t _ ↦
        (hsecond t).continuousAt.continuousWithinAt
      exact hcontinuous.congr fun t ht ↦ hderivWithin t ht
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 1 f interval) (Ioo (0 : ℝ) 1) := by
    intro t ht
    rw [iteratedDerivWithin_one]
    exact (hfirstDerivative t ht).differentiableAt.differentiableWithinAt
  have hcontDiffUnordered : ContDiffOn ℝ 1 f (uIcc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one, interval] using hcontDiff
  have hdiffUnordered : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc (0 : ℝ) 1))
      (uIoo (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one, uIoo_of_le zero_le_one, interval] using hdiff
  obtain ⟨t, ht, htaylor⟩ :=
    taylor_mean_remainder_lagrange (f := f) (x := 1) (x₀ := 0) (n := 1) zero_ne_one
      hcontDiffUnordered hdiffUnordered
  have htIoo : t ∈ Ioo (0 : ℝ) 1 := by
    simpa only [uIoo_of_le zero_le_one] using ht
  have htaylorOrdered :
      f 1 - taylorWithinEval f 1 interval 0 1 =
        iteratedDerivWithin (1 + 1) f interval t * (1 - 0) ^ (1 + 1) /
          (Nat.factorial (1 + 1) : ℝ) := by
    simpa only [uIcc_of_le zero_le_one, interval] using htaylor
  have htIcc : t ∈ interval := ⟨htIoo.1.le, htIoo.2.le⟩
  have hsecondWithin : iteratedDerivWithin 2 f interval t = f'' t := by
    simpa only [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDerivWithin_succ,
      iteratedDerivWithin_zero, iteratedDerivWithin_one] using
      (hfirstDerivative t htIoo).hasDerivWithinAt.derivWithin (hunique t htIcc)
  have hpolynomial : taylorWithinEval f 1 interval 0 1 = f 0 + f' 0 := by
    rw [show (1 : ℕ) = 0 + 1 by norm_num, taylorWithinEval_succ,
      taylor_within_zero_eval]
    norm_num
    exact hderivWithin 0 (by norm_num [interval])
  rw [hpolynomial, hsecondWithin] at htaylorOrdered
  norm_num at htaylorOrdered
  have hcurvature : f'' t / 2 ≤ H / 2 := by
    exact div_le_div_of_nonneg_right (hbound t (by simpa only [interval] using htIcc))
      (by norm_num)
  linarith [htaylorOrdered]

/-- The all-time population-loss line derivatives and an explicit bound for
their second variation imply the one-step affine-line Taylor estimate. -/
theorem populationLoss_parameterPerturb_one_le_of_lineSecondVariation_le {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (H : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      populationLossLineSecondVariationAlong fixed parameters direction target t ≤ H) :
    populationLoss fixed (parameterPerturb parameters direction 1) target ≤
      populationLoss fixed parameters target +
        populationLossLineDerivative fixed parameters direction target 0 + H / 2 := by
  simpa only [parameterPerturb_zero] using
    taylor_one_upper_of_hasDerivAt_second_le
      (fun t ↦ populationLoss fixed (parameterPerturb parameters direction t) target)
      (populationLossLineDerivative fixed parameters direction target)
      (populationLossLineSecondVariationAlong fixed parameters direction target) H
      (fun t ↦ hasDerivAt_populationLoss_parameterPerturb_along_line fixed parameters direction
        htarget t)
      (fun t ↦ hasDerivAt_populationLossLineDerivative_along fixed parameters direction htarget t)
      hbound

/-- A negative initial line slope turns the Taylor estimate into an explicit
one-step descent inequality. -/
theorem populationLoss_parameterPerturb_one_le_of_lineSecondVariation_le_of_initialSlope_le
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (H D : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      populationLossLineSecondVariationAlong fixed parameters direction target t ≤ H)
    (hslope : populationLossLineDerivative fixed parameters direction target 0 ≤ -D) :
    populationLoss fixed (parameterPerturb parameters direction 1) target ≤
      populationLoss fixed parameters target - D + H / 2 := by
  have hTaylor := populationLoss_parameterPerturb_one_le_of_lineSecondVariation_le
    fixed parameters direction htarget H hbound
  linarith

/-- If the negative initial slope dominates half the curvature bound, the
affine-line update strictly decreases population loss. -/
theorem populationLoss_parameterPerturb_one_lt_of_lineSecondVariation_le_of_half_lt_slope
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (H D : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      populationLossLineSecondVariationAlong fixed parameters direction target t ≤ H)
    (hslope : populationLossLineDerivative fixed parameters direction target 0 ≤ -D)
    (hdescent : H / 2 < D) :
    populationLoss fixed (parameterPerturb parameters direction 1) target <
      populationLoss fixed parameters target := by
  have hTaylor :=
    populationLoss_parameterPerturb_one_le_of_lineSecondVariation_le_of_initialSlope_le
      fixed parameters direction htarget H D hbound hslope
  linarith

end

end MMNNTrain
