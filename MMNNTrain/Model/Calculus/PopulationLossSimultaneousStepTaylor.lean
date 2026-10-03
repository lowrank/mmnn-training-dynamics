import MMNNTrain.Model.Calculus.PopulationLossLineTaylorDescent

/-!
Taylor estimates for an actual simultaneous-GD endpoint.  The curvature
assumption is stated over the true negative-time interval `[-eta, 0]`.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Reparameterizing a twice differentiable line from `[-eta, 0]` to `[0, 1]`
gives a Taylor upper estimate with the correct linear and quadratic scales. -/
theorem taylor_neg_scale_upper_of_hasDerivAt_second_le
    (f f' f'' : ℝ → ℝ) (eta H : ℝ) (heta : 0 ≤ eta)
    (hfirst : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hsecond : ∀ t : ℝ, HasDerivAt f' (f'' t) t)
    (hbound : ∀ t ∈ Icc (-eta) 0, f'' t ≤ H) :
    f (-eta) ≤ f 0 - eta * f' 0 + eta ^ 2 * H / 2 := by
  let g : ℝ → ℝ := fun s ↦ f (-eta * s)
  let g' : ℝ → ℝ := fun s ↦ -eta * f' (-eta * s)
  let g'' : ℝ → ℝ := fun s ↦ eta ^ 2 * f'' (-eta * s)
  have hscalar (s : ℝ) : HasDerivAt (fun u : ℝ ↦ -eta * u) (-eta) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-eta)
  have hgfirst (s : ℝ) : HasDerivAt g (g' s) s := by
    have hcoefficient : f' (-eta * s) * -eta = -eta * f' (-eta * s) := by ring
    simpa only [g, g', Function.comp_def, hcoefficient] using
      (hfirst (-eta * s)).comp s (hscalar s)
  have hgsecond (s : ℝ) : HasDerivAt g' (g'' s) s := by
    have hcomposed := (hsecond (-eta * s)).comp s (hscalar s)
    have hcoefficient : -eta * (f'' (-eta * s) * -eta) =
        eta ^ 2 * f'' (-eta * s) := by ring
    simpa only [g', g'', Function.comp_def, hcoefficient] using hcomposed.const_mul (-eta)
  have hgbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : g'' s ≤ eta ^ 2 * H := by
    have htime : -eta * s ∈ Icc (-eta) 0 := by
      constructor
      · nlinarith [mul_nonneg heta hs.1, mul_le_mul_of_nonneg_left hs.2 heta]
      · nlinarith [mul_nonneg heta hs.1]
    exact mul_le_mul_of_nonneg_left (hbound (-eta * s) htime) (sq_nonneg eta)
  have hTaylor := taylor_one_upper_of_hasDerivAt_second_le g g' g'' (eta ^ 2 * H)
    hgfirst hgsecond hgbound
  simpa only [g, g', mul_one, mul_zero, neg_zero, neg_mul, sub_eq_add_neg] using hTaylor

/-- A curvature bound along the true negative-time interval of an affine line
controls the population loss at its negative-time endpoint. -/
theorem populationLoss_parameterPerturb_neg_le_of_lineSecondVariation_le {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta H : ℝ) (heta : 0 ≤ eta)
    (hbound : ∀ t ∈ Icc (-eta) 0,
      populationLossLineSecondVariationAlong fixed parameters direction target t ≤ H) :
    populationLoss fixed (parameterPerturb parameters direction (-eta)) target ≤
      populationLoss fixed parameters target -
        eta * populationLossLineDerivative fixed parameters direction target 0 +
          eta ^ 2 * H / 2 := by
  simpa only [parameterPerturb_zero] using
    taylor_neg_scale_upper_of_hasDerivAt_second_le
      (fun t ↦ populationLoss fixed (parameterPerturb parameters direction t) target)
      (populationLossLineDerivative fixed parameters direction target)
      (populationLossLineSecondVariationAlong fixed parameters direction target) eta H heta
      (fun t ↦ hasDerivAt_populationLoss_parameterPerturb_along_line fixed parameters direction
        htarget t)
      (fun t ↦ hasDerivAt_populationLossLineDerivative_along fixed parameters direction htarget t)
      hbound

/-- The negative-time Taylor estimate written at the simultaneous-GD endpoint. -/
theorem populationLoss_simultaneousStep_le_of_lineSecondVariation_le {n r : ℕ}
    (fixed : FixedParameters n r) (parameters gradient : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta H : ℝ) (heta : 0 ≤ eta)
    (hbound : ∀ t ∈ Icc (-eta) 0,
      populationLossLineSecondVariationAlong fixed parameters gradient target t ≤ H) :
    populationLoss fixed (simultaneousStep parameters gradient eta) target ≤
      populationLoss fixed parameters target -
        eta * populationLossLineDerivative fixed parameters gradient target 0 +
          eta ^ 2 * H / 2 := by
  rw [← parameterPerturb_neg_eq_simultaneousStep]
  exact populationLoss_parameterPerturb_neg_le_of_lineSecondVariation_le
    fixed parameters gradient htarget eta H heta hbound

/-- At a true population-gradient step, the initial slope is exactly minus the
gradient norm squared, while curvature is still bounded on `[-eta, 0]`. -/
theorem populationLoss_populationGradientStep_le_of_lineSecondVariation_le {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta H : ℝ) (heta : 0 ≤ eta)
    (hbound : ∀ t ∈ Icc (-eta) 0,
      populationLossLineSecondVariationAlong fixed parameters
        (populationGradient fixed parameters target) target t ≤ H) :
    populationLoss fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) target ≤
      populationLoss fixed parameters target -
        eta * trainableNormSq (populationGradient fixed parameters target) + eta ^ 2 * H / 2 := by
  have hstep := populationLoss_simultaneousStep_le_of_lineSecondVariation_le
    fixed parameters (populationGradient fixed parameters target) htarget eta H heta hbound
  have hslope : populationLossLineDerivative fixed parameters
      (populationGradient fixed parameters target) target 0 =
      trainableNormSq (populationGradient fixed parameters target) := by
    simpa only [populationLossLineDerivative, parameterPerturb_zero,
      networkFirstVariationAlong_zero, trainableNormSq] using
      (trainableInner_populationGradient fixed parameters
        (populationGradient fixed parameters target) htarget).symm
  rw [hslope] at hstep
  exact hstep

end

end MMNNTrain
