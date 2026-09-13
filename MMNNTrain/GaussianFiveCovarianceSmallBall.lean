import MMNNTrain.GaussianFiveSmallBall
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
