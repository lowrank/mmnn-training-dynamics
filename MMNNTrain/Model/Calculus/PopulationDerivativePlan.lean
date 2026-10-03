import MMNNTrain.Model.Network.GradientInterface
import MMNNTrain.Model.Calculus.ResidualRegularity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
A reusable dominated-differentiation route for the MMNN population loss.

The essential analytic theorem is Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`.  This file specializes it
to the normalized source measure, then records precisely the hypotheses that
turn it into a derivative certificate for the concrete population loss along
one affine trainable direction.  Establishing the pointwise derivatives and
their uniform domination for the MMNN architecture is deliberately left to
the model-specific calculus module; this module does not postulate them.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Differentiation under the manuscript's normalized source integral.  The
uniform derivative bound is required to be integrable for the *same* source
measure, and the neighborhood `s` is shared by almost every source point. -/
theorem hasDerivAt_normalizedIntegral_of_dominated_loc_of_deriv_le
    {F F' : ℝ → ℝ → ℝ} {t₀ : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (hs : s ∈ nhds t₀)
    (hF_meas : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (F t) normalizedIntervalMeasure)
    (hF_int : Integrable (F t₀) normalizedIntervalMeasure)
    (hF'_meas : AEStronglyMeasurable (F' t₀) normalizedIntervalMeasure)
    (h_bound : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ t ∈ s,
      ‖F' t x‖ ≤ bound x)
    (hbound_int : Integrable bound normalizedIntervalMeasure)
    (h_deriv : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ t ∈ s,
      HasDerivAt (fun u => F u x) (F' t x) t) :
    Integrable (F' t₀) normalizedIntervalMeasure ∧
      HasDerivAt (fun t => ∫ x, F t x ∂normalizedIntervalMeasure)
        (∫ x, F' t₀ x ∂normalizedIntervalMeasure) t₀ :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_deriv

/-- Rewriting a pointwise derivative as twice a candidate integrand cancels
the `1 / 2` in the population loss.  This is the algebraic final step after
the dominated-differentiation theorem has supplied the integral derivative. -/
theorem hasDerivAt_half_normalizedIntegral_of_pointwise_twice
    {F F' : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (hderiv : HasDerivAt (fun t => ∫ x, F t x ∂normalizedIntervalMeasure)
      (∫ x, F' 0 x ∂normalizedIntervalMeasure) 0)
    (hF'_zero : F' 0 = fun x => 2 * q x) :
    HasDerivAt (fun t => (1 / 2) * ∫ x, F t x ∂normalizedIntervalMeasure)
      (∫ x, q x ∂normalizedIntervalMeasure) 0 := by
  rw [hF'_zero, integral_const_mul] at hderiv
  have hscale : (1 / 2 : ℝ) * (2 * ∫ x, q x ∂normalizedIntervalMeasure) =
      ∫ x, q x ∂normalizedIntervalMeasure := by
    ring
  rw [← hscale]
  exact hderiv.const_mul (1 / 2)

/-- A dominated pointwise derivative certificate for the squared residual
along `parameterPerturb` differentiates the actual population loss.  The
function `F` is explicitly tied to the squared MMNN residual; all analytic
conditions remain hypotheses to be proved from the architecture. -/
theorem hasDerivAt_populationLoss_along_parameterPerturb_of_dominated
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) {F F' : ℝ → ℝ → ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (hF : ∀ t, F t = fun x =>
      residual fixed (parameterPerturb parameters direction t) target x ^ 2)
    (hs : s ∈ nhds (0 : ℝ))
    (hF_meas : ∀ᶠ t in nhds (0 : ℝ),
      AEStronglyMeasurable (F t) normalizedIntervalMeasure)
    (hF_int : Integrable (F 0) normalizedIntervalMeasure)
    (hF'_meas : AEStronglyMeasurable (F' 0) normalizedIntervalMeasure)
    (h_bound : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ t ∈ s,
      ‖F' t x‖ ≤ bound x)
    (hbound_int : Integrable bound normalizedIntervalMeasure)
    (h_deriv : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ t ∈ s,
      HasDerivAt (fun u => F u x) (F' t x) t) :
    Integrable (F' 0) normalizedIntervalMeasure ∧
      HasDerivAt
        (fun t => populationLoss fixed (parameterPerturb parameters direction t) target)
        ((1 / 2) * ∫ x, F' 0 x ∂normalizedIntervalMeasure) 0 := by
  obtain ⟨hF'_int, hderiv⟩ :=
    hasDerivAt_normalizedIntegral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound hbound_int h_deriv
  refine ⟨hF'_int, ?_⟩
  have h_loss :
      (fun t => populationLoss fixed (parameterPerturb parameters direction t) target) =
        fun t => (1 / 2) * ∫ x, F t x ∂normalizedIntervalMeasure := by
    funext t
    simp only [populationLoss, populationNormSq]
    rw [hF t]
  rw [h_loss]
  exact hderiv.const_mul (1 / 2)

end

end MMNNTrain
