import MMNNTrain.OuterCovarianceStoppedBallPL
import MMNNTrain.OuterFeatureL2StoppedBall

/-!
An explicit deterministic feature-continuity substitution for the
covariance-to-stopped-ball PL handoff.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A center covariance ridge and a uniform outer-weight row envelope give
the exact product-tangent-energy lower bound on a genuine trainable ball.
The covariance ridge remains the separate probabilistic/analytic input. -/
theorem productTangentKernelEnergyLowerOnTrainableBall_of_covariance_lower_and_rowBound
    {n r : ℕ} (fixed : FixedParameters n r) (center : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (radius κ W : ℝ)
    (hradius : 0 ≤ radius) (hW : 0 ≤ W) (hn : n ≠ 0)
    (hrow : ∀ k, ∑ i, |fixed.outerWeight k i| ≤ W)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤ inner ℝ (normalizedOutputFeatureCovariance fixed center f) f) :
    ProductTangentKernelEnergyLowerOnTrainableBall fixed center target radius
      ((n : ℝ) * (2 * (κ - 2 * (W * ((n : ℝ) + 1) * radius)))) := by
  have hε : 0 ≤ W * ((n : ℝ) + 1) * radius :=
    mul_nonneg (mul_nonneg hW (by positivity)) hradius
  apply productTangentKernelEnergyLowerOnTrainableBall_of_normalizedOutputFeatureCovariance_lower
    fixed center htarget radius κ (W * ((n : ℝ) + 1) * radius) hε hn hlower
  intro parameters hball k
  calc
    ‖outerFeatureL2 fixed center k - outerFeatureL2 fixed parameters k‖ ≤
        (∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1) * radius :=
      norm_sub_outerFeatureL2_le_of_trainableEuclideanDistance_le fixed center parameters k
        radius hball
    _ = (∑ i, |fixed.outerWeight k i|) * (((n : ℝ) + 1) * radius) := by ring
    _ ≤ W * (((n : ℝ) + 1) * radius) :=
      mul_le_mul_of_nonneg_right (hrow k) (mul_nonneg (by positivity) hradius)
    _ = W * ((n : ℝ) + 1) * radius := by ring

end

end MMNNTrain
