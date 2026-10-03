import MMNNTrain.Model.Calculus.PopulationLossDifferentiability
import MMNNTrain.Model.Calculus.SecondVariationRegularity

/-!
The exact second derivative of population loss along one affine parameter
line.  Compact domination justifies the second integral interchange at the
base point; this remains an identity, not a quantitative Hessian bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The first-derivative integrand of population loss along an affine
parameter line. -/
def populationLossLineDerivative {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (target : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, residual fixed (parameterPerturb parameters direction t) target x *
    networkFirstVariationAlong fixed parameters direction t x ∂normalizedIntervalMeasure

/-- The exact quadratic second variation of population loss at the base of
an affine parameter line. -/
def populationLossLineSecondVariation {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (target : ℝ → ℝ) : ℝ :=
  ∫ x, networkFirstVariation fixed parameters direction x ^ 2 +
    residual fixed parameters target x * networkSecondVariationAlong fixed parameters direction 0 x
      ∂normalizedIntervalMeasure

/-- The known first derivative of population loss is the value at zero of
the explicit line-derivative function. -/
theorem hasDerivAt_populationLoss_parameterPerturb_with_lineDerivative {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    HasDerivAt
      (fun t => populationLoss fixed (parameterPerturb parameters direction t) target)
      (populationLossLineDerivative fixed parameters direction target 0) 0 := by
  simpa only [populationLossLineDerivative, parameterPerturb_zero,
    networkFirstVariationAlong_zero] using
    hasDerivAt_populationLoss_parameterPerturb fixed parameters direction htarget

/-- Differentiating the explicit population-loss line derivative gives the
literal second-variation integral. -/
theorem hasDerivAt_populationLossLineDerivative {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    HasDerivAt (populationLossLineDerivative fixed parameters direction target)
      (populationLossLineSecondVariation fixed parameters direction target) 0 := by
  let F : ℝ → ℝ → ℝ := fun t x =>
    2 * residual fixed (parameterPerturb parameters direction t) target x *
      networkFirstVariationAlong fixed parameters direction t x
  let F' : ℝ → ℝ → ℝ := fun t x =>
    2 * networkFirstVariationAlong fixed parameters direction t x ^ 2 +
      2 * residual fixed (parameterPerturb parameters direction t) target x *
        networkSecondVariationAlong fixed parameters direction t x
  have hF_joint : Continuous (fun z : ℝ × ℝ => F z.1 z.2) := by
    simpa only [F] using
      continuous_residual_sq_derivative_parameterPerturb_joint fixed parameters direction htarget
  have hF'_joint : Continuous (fun z : ℝ × ℝ => F' z.1 z.2) := by
    simpa only [F'] using
      continuous_residual_sq_second_derivative_parameterPerturb_joint fixed parameters direction
        htarget
  obtain ⟨C, _hC_nonneg, hC_integrable, hC_bound⟩ :=
    exists_integrable_const_norm_bound_on_unitSquare F' hF'_joint
  have hs : Set.Icc (-1 : ℝ) 1 ∈ nhds (0 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) Set.Ioo_subset_Icc_self
  have hF_cont (t : ℝ) : Continuous (F t) := by
    simpa only [Function.comp_def, id_eq] using
      hF_joint.comp (continuous_const.prodMk continuous_id)
  have hF'_cont (t : ℝ) : Continuous (F' t) := by
    simpa only [Function.comp_def, id_eq] using
      hF'_joint.comp (continuous_const.prodMk continuous_id)
  have hF_meas : ∀ᶠ t in nhds (0 : ℝ),
      AEStronglyMeasurable (F t) normalizedIntervalMeasure :=
    Filter.Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable
  have hF_int : Integrable (F 0) normalizedIntervalMeasure := by
    simpa only [F, parameterPerturb_zero, networkFirstVariationAlong_zero, mul_assoc] using
      (integrable_residual_mul_networkFirstVariation_normalizedIntervalMeasure
        fixed parameters direction htarget).const_mul (2 : ℝ)
  have hF'_meas : AEStronglyMeasurable (F' 0) normalizedIntervalMeasure :=
    (hF'_cont 0).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖F' t x‖ ≤ (fun _ : ℝ => C) x := by
    filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure] with x hx
    intro t ht
    exact hC_bound t ht x hx
  have h_deriv : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun u => F u x) (F' t x) t :=
    Filter.Eventually.of_forall fun x t _ => by
      simpa only [F, F'] using
        hasDerivAt_residual_sq_derivative_parameterPerturb_along
          fixed parameters direction target t x
  obtain ⟨_, hderiv⟩ :=
    hasDerivAt_normalizedIntegral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound hC_integrable h_deriv
  have hline : populationLossLineDerivative fixed parameters direction target =
      fun t => (1 / 2) * ∫ x, F t x ∂normalizedIntervalMeasure := by
    funext t
    unfold populationLossLineDerivative
    dsimp only [F]
    rw [show (fun x => 2 * residual fixed (parameterPerturb parameters direction t) target x *
        networkFirstVariationAlong fixed parameters direction t x) = fun x =>
          2 * (residual fixed (parameterPerturb parameters direction t) target x *
            networkFirstVariationAlong fixed parameters direction t x) by
          funext x
          ring, integral_const_mul]
    ring
  have hF'_zero : F' 0 = fun x =>
      2 * (networkFirstVariation fixed parameters direction x ^ 2 +
        residual fixed parameters target x *
          networkSecondVariationAlong fixed parameters direction 0 x) := by
    funext x
    simp only [F', parameterPerturb_zero, networkFirstVariationAlong_zero]
    ring
  rw [hline]
  have hscaled := hderiv.const_mul (1 / 2 : ℝ)
  rw [hF'_zero, integral_const_mul] at hscaled
  have hscale : (1 / 2 : ℝ) *
      (2 * ∫ x, networkFirstVariation fixed parameters direction x ^ 2 +
        residual fixed parameters target x *
          networkSecondVariationAlong fixed parameters direction 0 x
          ∂normalizedIntervalMeasure) =
      populationLossLineSecondVariation fixed parameters direction target := by
    unfold populationLossLineSecondVariation
    ring
  rw [hscale] at hscaled
  exact hscaled

end

end MMNNTrain
