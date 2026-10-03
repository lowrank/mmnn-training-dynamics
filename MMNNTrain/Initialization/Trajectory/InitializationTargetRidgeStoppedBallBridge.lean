import MMNNTrain.Model.Operators.OuterCovarianceTargetResidualStoppedBallPL
import MMNNTrain.Dynamics.StoppedPath.StoppedRegionPL

/-!
# Target-ridge handoff to the stopped-ball energy field

A ridge only on the two-generator target subspace is sufficient for the
stopped dynamics once residuals remain relatively target-aligned throughout
the declared ball.  This file packages the existing pointwise covariance-to-PL
estimate into the uniform product-tangent energy field consumed by the
stopped-region machinery.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A target-subspace ridge at the literal first-kick center, together with a
uniform relative target-residual estimate on a trainable ball, supplies the
exact ballwise product-tangent energy lower bound used by stopped dynamics. -/
theorem fullEntryEvent_productTangentKernelEnergyLowerOnTrainableBall_of_targetRidge
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H eta radius kappa relativeError : ℝ)
    (hW : 0 ≤ W) (hradius : 0 ≤ radius) (hkappa : 0 ≤ kappa)
    (hrelativeError : 0 ≤ relativeError)
    (hrelativeError_lt_one : relativeError < 1) (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        kappa * ‖f‖ ^ 2 ≤
          inner ℝ
            (normalizedOutputFeatureCovariance (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) eta) f) f)
    (hresidual : ∀ parameters,
      trainableEuclideanDistance
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta) parameters ≤ radius →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters
              target.continuous_eval)‖ ≤
        relativeError *
          ‖residualL2 (decodeInitialization z).1 parameters
            target.continuous_eval‖) :
    ProductTangentKernelEnergyLowerOnTrainableBall
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) eta)
      target.eval radius
      ((n : ℝ) *
        (2 * ((kappa * (1 - relativeError) ^ 2 - 2 * relativeError) -
          2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius)))) := by
  let center := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval) eta
  intro parameters hball
  rw [← trainableNormSq_populationGradient_eq_product_tangentKernel_energy
    (decodeInitialization z).1 parameters target.continuous_eval]
  exact fullEntryEvent_populationGradient_pl_of_targetCovariance_lower_relativeResidual_ball
    target B A W H hW z hz center parameters radius kappa relativeError
      hradius hkappa hrelativeError hrelativeError_lt_one hn hball
      htarget (hresidual parameters hball)

end RealTrigPolynomial

end

end MMNNTrain
