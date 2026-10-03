import MMNNTrain.Model.Calculus.LineNetworkRegularity
import MMNNTrain.Model.Analysis.CompactDomination
import MMNNTrain.Model.Calculus.PopulationDerivativePlan
import MMNNTrain.Model.Calculus.ResidualFirstVariation
import Mathlib.MeasureTheory.Measure.Module

/-!
The concrete population-loss directional derivative.  Compact rectangle
domination supplies the uniform integrable bound needed to invoke Mathlib's
parametric-integral differentiation theorem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The normalized source measure is almost everywhere supported on the
manuscript's source interval. -/
theorem ae_mem_unitInterval_normalizedIntervalMeasure :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- Along every affine trainable direction, a continuous target gives the
exact population-loss directional derivative obtained by differentiating the
squared residual under the normalized source integral. -/
theorem hasDerivAt_populationLoss_parameterPerturb {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    HasDerivAt
      (fun t => populationLoss fixed (parameterPerturb parameters direction t) target)
      (∫ x, residual fixed parameters target x *
        networkFirstVariation fixed parameters direction x ∂normalizedIntervalMeasure) 0 := by
  let F : ℝ → ℝ → ℝ := fun t x =>
    residual fixed (parameterPerturb parameters direction t) target x ^ 2
  let F' : ℝ → ℝ → ℝ := fun t x =>
    2 * residual fixed (parameterPerturb parameters direction t) target x *
      networkFirstVariationAlong fixed parameters direction t x
  have hF_joint : Continuous (fun z : ℝ × ℝ => F z.1 z.2) := by
    change Continuous (fun z : ℝ × ℝ =>
      residual fixed (parameterPerturb parameters direction z.1) target z.2 ^ 2)
    convert! (continuous_residual_parameterPerturb_joint fixed parameters direction htarget).pow 2
      using 1
  have hF'_joint : Continuous (fun z : ℝ × ℝ => F' z.1 z.2) := by
    simpa only [F'] using
      continuous_residual_sq_derivative_parameterPerturb_joint fixed parameters direction htarget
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
    dsimp only [F]
    simpa only [parameterPerturb_zero] using
      integrable_residual_sq_normalizedIntervalMeasure fixed parameters htarget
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
        hasDerivAt_residual_sq_parameterPerturb_along fixed parameters direction target t x
  obtain ⟨_, hpopulation⟩ :=
    hasDerivAt_populationLoss_along_parameterPerturb_of_dominated
      fixed parameters direction target (F := F) (F' := F')
      (bound := fun _ : ℝ => C) (fun t => rfl) hs hF_meas hF_int hF'_meas h_bound
      hC_integrable h_deriv
  have hF'_zero : F' 0 = fun x =>
      2 * (residual fixed parameters target x *
        networkFirstVariation fixed parameters direction x) := by
    funext x
    simp only [F', parameterPerturb_zero, networkFirstVariationAlong_zero]
    ring
  rw [hF'_zero, integral_const_mul] at hpopulation
  have hscale : (1 / 2 : ℝ) *
      (2 * ∫ x, residual fixed parameters target x *
        networkFirstVariation fixed parameters direction x ∂normalizedIntervalMeasure) =
      ∫ x, residual fixed parameters target x *
        networkFirstVariation fixed parameters direction x ∂normalizedIntervalMeasure := by
    ring
  rw [← hscale]
  exact hpopulation

end

end MMNNTrain
