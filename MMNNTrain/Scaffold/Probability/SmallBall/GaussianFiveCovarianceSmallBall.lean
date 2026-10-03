import MMNNTrain.Scaffold.Probability.SmallBall.GaussianFiveSmallBall
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
An explicit five-coordinate Gaussian small-ball estimate from diagonal covariance.

This is only the generic Gaussian-to-independence reduction; identifying suitable
coordinates and proving their covariance and variance hypotheses is left to callers.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A jointly Gaussian real five-vector with zero off-diagonal covariance has independent
coordinates, so coordinatewise variance lower bounds give the explicit box small-ball bound. -/
theorem measure_finFive_abs_le_of_joint_hasGaussianLaw_of_covariance_eq_zero_of_sq_le_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 5 → Ω → ℝ}
    (hGaussian : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hcovariance : ∀ i j : Fin 5, i ≠ j → cov[X i, X j; P] = 0) {s u : ℝ}
    (hs : 0 < s) (hvariance : ∀ i, s ^ 2 ≤ Var[X i; P]) :
    P {ω | ∀ i, |X i ω| ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  apply measure_finFive_abs_le_of_iIndepFun_of_sq_le_variance
  · exact fun i ↦ hGaussian.eval i
  · exact hGaussian.iIndepFun_of_covariance_eq_zero hcovariance
  · exact hs
  · exact hvariance

end

end MMNNTrain


/-!
Five-coordinate Gaussian small balls are stable under deterministic
translation.  The density estimate is uniform in the mean, so no centeredness
assumption is needed.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A deterministic translation of a jointly Gaussian five-vector retains
the covariance/variance small-ball bound of the original vector. -/
theorem measure_finFive_abs_le_of_joint_hasGaussianLaw_const_add
    {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega}
    {X : Fin 5 → Omega → ℝ} (c : Fin 5 → ℝ)
    (hGaussian : HasGaussianLaw (fun omega ↦ (X · omega)) P)
    (hcovariance : ∀ i j : Fin 5, i ≠ j → cov[X i, X j; P] = 0)
    {s u : ℝ} (hs : 0 < s) (hvariance : ∀ i, s ^ 2 ≤ Var[X i; P]) :
    P {omega | ∀ i, |c i + X i omega| ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let _ : IsProbabilityMeasure P := hGaussian.isProbabilityMeasure
  apply measure_finFive_abs_le_of_joint_hasGaussianLaw_of_covariance_eq_zero_of_sq_le_variance
    (X := fun i omega ↦ c i + X i omega)
  · let _ : IsGaussian (P.map (fun omega ↦ (X · omega))) := hGaussian.isGaussian_map
    let Y : Omega → Fin 5 → ℝ := fun omega ↦ c + (X · omega)
    have hmap : P.map Y = (P.map (fun omega ↦ (X · omega))).map (fun x ↦ c + x) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hGaussian.aemeasurable]
      rfl
    let _ : IsGaussian (P.map Y) := by
      rw [hmap]
      infer_instance
    exact IsGaussian.hasGaussianLaw
  · intro i j hij
    rw [covariance_const_add_left (hGaussian.eval i).integrable (c i),
      covariance_const_add_right (hGaussian.eval j).integrable (c j)]
    exact hcovariance i j hij
  · exact hs
  · intro i
    rw [variance_const_add (hGaussian.eval i).aemeasurable.aestronglyMeasurable (c i)]
    exact hvariance i

end

end MMNNTrain
