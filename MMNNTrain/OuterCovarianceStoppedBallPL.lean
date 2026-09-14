import MMNNTrain.OuterCovariancePerturbationPL
import MMNNTrain.StoppedRegionPL

/-!
The covariance-to-stopped-ball PL handoff.  A reference covariance ridge and
uniform feature continuity on a genuine ball give the exact product-tangent
energy lower bound required by the stopped-region descent interface.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A covariance lower form at the ball center and a uniform output-feature
perturbation bound throughout the ball give the exact product-tangent-energy
lower bound there.  The covariance ridge and uniform feature bound remain
explicit analytic hypotheses. -/
theorem productTangentKernelEnergyLowerOnTrainableBall_of_normalizedOutputFeatureCovariance_lower
    {n r : ℕ} (fixed : FixedParameters n r) (center : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (radius κ ε : ℝ) (hε : 0 ≤ ε) (hn : n ≠ 0)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤ inner ℝ (normalizedOutputFeatureCovariance fixed center f) f)
    (hclose : ∀ parameters, trainableEuclideanDistance center parameters ≤ radius → ∀ k,
      ‖outerFeatureL2 fixed center k - outerFeatureL2 fixed parameters k‖ ≤ ε) :
    ProductTangentKernelEnergyLowerOnTrainableBall fixed center target radius
      ((n : ℝ) * (2 * (κ - 2 * ε))) := by
  intro parameters hparameters
  rw [← trainableNormSq_populationGradient_eq_product_tangentKernel_energy
    fixed parameters htarget]
  exact populationGradient_pl_of_normalizedOutputFeatureCovariance_lower_and_outerFeatureL2_close
    fixed center parameters htarget κ ε hε hn hlower (hclose parameters hparameters)

end

end MMNNTrain
