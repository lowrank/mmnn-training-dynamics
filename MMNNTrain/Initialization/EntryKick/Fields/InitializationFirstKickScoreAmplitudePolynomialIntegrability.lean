import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreAmplitudePolynomial
import MMNNTrain.Model.Operators.InnerKernelRegularity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
Continuity-based integrability for the coefficient functions in the exact
initial hidden-kick amplitude polynomial.  This removes only an analytic
side condition; it does not make the degree-two score conditionally Gaussian.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem continuous_initialOuterFeatureFromEnvironment_for_score
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    Continuous (fun x ↦ initialOuterFeatureFromEnvironment e k x) := by
  have hEq : (fun x ↦ initialOuterFeatureFromEnvironment e k x) =
      outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k := by
    funext x
    rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  rw [hEq]
  exact continuous_outerFeature _ _ k

/-- A continuous target and test section make every linear score coefficient
integrable on the normalized compact source interval. -/
theorem integrable_initialHiddenKickScoreLinearCoefficient_integrand
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (i : Fin r) (l : Fin n) (htarget : Continuous target) (hv : Continuous v) :
    Integrable (fun y ↦
      initialResidualOffset e target y * initialHiddenResponseFeature e l i y * v y)
      normalizedIntervalMeasure := by
  have hcontinuous : Continuous (fun y ↦
      initialResidualOffset e target y * initialHiddenResponseFeature e l i y * v y) := by
    unfold initialResidualOffset
    exact ((continuous_const.sub htarget).mul
      (continuous_initialHiddenResponseFeature e l i)).mul hv
  rw [normalizedIntervalMeasure]
  exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)

/-- A continuous test section makes every quadratic score coefficient
integrable on the normalized compact source interval. -/
theorem integrable_initialHiddenKickScoreQuadraticCoefficient_integrand
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ)
    (i : Fin r) (k l : Fin n) (hv : Continuous v) :
    Integrable (fun y ↦
      initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y)
      normalizedIntervalMeasure := by
  have hcontinuous : Continuous (fun y ↦
      initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y) :=
    ((continuous_initialOuterFeatureFromEnvironment_for_score e k).mul
      (continuous_initialHiddenResponseFeature e l i)).mul hv
  rw [normalizedIntervalMeasure]
  exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)

/-- The exact score polynomial expansion needs no extra integrability
hypotheses for continuous target and test sections. -/
theorem initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (v : ℝ → ℝ) (i : Fin r) (htarget : Continuous target) (hv : Continuous v) :
    initialHiddenKickScore e target a v i =
      (∑ l, a l * initialHiddenKickScoreLinearCoefficient e target v i l) +
        ∑ k, ∑ l, a k * a l * initialHiddenKickScoreQuadraticCoefficient e v i k l := by
  apply initialHiddenKickScore_eq_amplitude_linear_add_quadratic
  · intro l
    exact integrable_initialHiddenKickScoreLinearCoefficient_integrand e target v i l htarget hv
  · intro k l
    exact integrable_initialHiddenKickScoreQuadraticCoefficient_integrand e v i k l hv

/-- The continuous normalized inner kernel supplies the test-section
hypothesis for every exact point score. -/
theorem initialHiddenKickPointScore_eq_amplitude_linear_add_quadratic_of_continuous
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (htarget : Continuous target) :
    initialHiddenKickPointScore e target a fixed x i =
      (∑ l, a l * initialHiddenKickScoreLinearCoefficient e target (innerKernel fixed x) i l) +
        ∑ k, ∑ l, a k * a l *
          initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l := by
  simpa only [initialHiddenKickPointScore] using
    initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous e target a
      (innerKernel fixed x) i htarget (continuous_innerKernel_right fixed x)

end

end MMNNTrain
