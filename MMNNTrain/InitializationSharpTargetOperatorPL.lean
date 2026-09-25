import MMNNTrain.OuterCovarianceTargetResidualStoppedBallPL
import MMNNTrain.StoppedRegionPL
import MMNNTrain.InitializationPostKickConcreteAmplitudeBlockTransport

/-!
# Target-local PL from operator transport

The output-amplitude block is enough for the product-tangent PL inequality.
This bridge accepts an operator-norm covariance displacement, so a sharp
projected-row/Hilbert--Schmidt transport estimate can replace the old
coordinatewise `r W (n+1) rho` feature-motion charge.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The literal output-amplitude covariance moves by at most twice the
motion of its normalized concrete synthesis operator. -/
theorem norm_sub_normalizedOutputFeatureCovariance_le_two_synthesis_motion
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) :
    ‖normalizedOutputFeatureCovariance fixed center -
        normalizedOutputFeatureCovariance fixed parameters‖ ≤
      2 * ‖normalizedOutputFeatureEuclideanSynthesis fixed center -
        normalizedOutputFeatureEuclideanSynthesis fixed parameters‖ := by
  let S := normalizedOutputFeatureEuclideanSynthesis fixed center
  let T := normalizedOutputFeatureEuclideanSynthesis fixed parameters
  rw [← finiteSourceFeatureCovariance_normalizedOutputFeatureEuclideanSynthesis hn,
    ← finiteSourceFeatureCovariance_normalizedOutputFeatureEuclideanSynthesis hn]
  change ‖S.comp (ContinuousLinearMap.adjoint S) -
      T.comp (ContinuousLinearMap.adjoint T)‖ ≤ 2 * ‖S - T‖
  calc
    _ ≤ ‖S - T‖ * (‖S‖ + ‖T‖) := norm_self_comp_adjoint_sub_le S T
    _ ≤ ‖S - T‖ * (1 + 1) := by
      gcongr
      · exact norm_normalizedOutputFeatureEuclideanSynthesis_le_one hn fixed center
      · exact norm_normalizedOutputFeatureEuclideanSynthesis_le_one hn fixed parameters
    _ = 2 * ‖S - T‖ := by ring

#print axioms norm_sub_normalizedOutputFeatureCovariance_le_two_synthesis_motion

namespace RealTrigPolynomial

/-- A target-subspace ridge at the center and a relative target residual
give a pointwise PL bound with exactly the operator perturbation loss. -/
theorem populationGradient_pl_of_targetCovariance_lower_relativeResidual_and_opNorm
    (target : RealTrigPolynomial) {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (kappa relativeError operatorError : ℝ)
    (hkappa : 0 ≤ kappa) (hrelativeError : 0 ≤ relativeError)
    (hrelativeError_lt_one : relativeError < 1) (hn : n ≠ 0)
    (htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      kappa * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance fixed center f) f)
    (hresidual : ‖residualL2 fixed parameters target.continuous_eval -
        target.targetL2StarProjection (residualL2 fixed parameters target.continuous_eval)‖ ≤
      relativeError * ‖residualL2 fixed parameters target.continuous_eval‖)
    (hoperator : ‖normalizedOutputFeatureCovariance fixed center -
      normalizedOutputFeatureCovariance fixed parameters‖ ≤ operatorError) :
    (n : ℝ) *
        (2 * ((kappa * (1 - relativeError) ^ 2 - 2 * relativeError) - operatorError)) *
          populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  let e := residualL2 fixed parameters target.continuous_eval
  let g := target.targetL2StarProjection e
  have htargetLower : kappa * ‖g‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed center g) g := by
    apply htarget
    rw [← target.range_targetL2StarProjection]
    exact ⟨e, rfl⟩
  have hgUpper : ‖g‖ ≤ ‖e‖ := target.norm_targetL2StarProjection_apply_le e
  have hgLower : (1 - relativeError) * ‖e‖ ≤ ‖g‖ := by
    have htriangle : ‖e‖ ≤ ‖e - g‖ + ‖g‖ := by
      calc
        ‖e‖ = ‖(e - g) + g‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hres : ‖e - g‖ ≤ relativeError * ‖e‖ := hresidual
    linarith
  have hgSq : (1 - relativeError) ^ 2 * ‖e‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    calc
      _ = ((1 - relativeError) * ‖e‖) ^ 2 := by ring
      _ ≤ ‖g‖ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mpr hgLower
  have hcross : 2 * ‖g‖ * ‖e - g‖ ≤ 2 * relativeError * ‖e‖ ^ 2 := by
    calc
      _ ≤ 2 * ‖g‖ * (relativeError * ‖e‖) :=
        mul_le_mul_of_nonneg_left hresidual (mul_nonneg (by norm_num) (norm_nonneg _))
      _ ≤ 2 * ‖e‖ * (relativeError * ‖e‖) := by
        gcongr
      _ = _ := by ring
  have hnear := quadratic_lower_of_nearby_vector
    (normalizedOutputFeatureCovariance fixed center)
    (normalizedOutputFeatureCovariance_isSelfAdjoint fixed center)
    (normalizedOutputFeatureCovariance_quadratic_nonneg fixed center)
    (opNorm_normalizedOutputFeatureCovariance_le_one hn fixed center)
    kappa e g htargetLower
  have hlocal :
      (kappa * (1 - relativeError) ^ 2 - 2 * relativeError) * ‖e‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance fixed center e) e := by
    calc
      _ = kappa * ((1 - relativeError) ^ 2 * ‖e‖ ^ 2) -
          2 * relativeError * ‖e‖ ^ 2 := by ring
      _ ≤ kappa * ‖g‖ ^ 2 - 2 * relativeError * ‖e‖ ^ 2 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hgSq hkappa) _
      _ ≤ kappa * ‖g‖ ^ 2 - 2 * ‖g‖ * ‖e - g‖ := sub_le_sub_left hcross _
      _ ≤ _ := hnear
  exact populationGradient_pl_of_localOutputCovariance_lower_and_opNorm_sub_le
    fixed center parameters target.continuous_eval
    (kappa * (1 - relativeError) ^ 2 - 2 * relativeError) operatorError hn
    (by simpa only [e] using hlocal) hoperator

/-- A uniform covariance operator bound and relative residual alignment
give the exact stopped-ball product-tangent PL field. -/
theorem productTangentKernelEnergyLowerOnTrainableBall_of_targetOperatorTransport
    (target : RealTrigPolynomial) {n r : ℕ} (fixed : FixedParameters n r)
    (center : TrainableParameters n r) (radius kappa relativeError operatorError : ℝ)
    (hkappa : 0 ≤ kappa) (hrelativeError : 0 ≤ relativeError)
    (hrelativeError_lt_one : relativeError < 1) (hn : n ≠ 0)
    (htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      kappa * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance fixed center f) f)
    (hresidual : ∀ parameters, trainableEuclideanDistance center parameters ≤ radius →
      ‖residualL2 fixed parameters target.continuous_eval -
        target.targetL2StarProjection (residualL2 fixed parameters target.continuous_eval)‖ ≤
      relativeError * ‖residualL2 fixed parameters target.continuous_eval‖)
    (hoperator : ∀ parameters, trainableEuclideanDistance center parameters ≤ radius →
      ‖normalizedOutputFeatureCovariance fixed center -
        normalizedOutputFeatureCovariance fixed parameters‖ ≤ operatorError) :
    ProductTangentKernelEnergyLowerOnTrainableBall fixed center target.eval radius
      ((n : ℝ) *
        (2 * ((kappa * (1 - relativeError) ^ 2 - 2 * relativeError) - operatorError))) := by
  intro parameters hball
  rw [← trainableNormSq_populationGradient_eq_product_tangentKernel_energy
    fixed parameters target.continuous_eval]
  exact target.populationGradient_pl_of_targetCovariance_lower_relativeResidual_and_opNorm
    fixed center parameters kappa relativeError operatorError hkappa hrelativeError
    hrelativeError_lt_one hn htarget (hresidual parameters hball)
    (hoperator parameters hball)

/-- A uniform bound on the *concrete* output-amplitude synthesis is enough;
the hidden tangent block is not needed for this PL lower bound. -/
theorem productTangentKernelEnergyLowerOnTrainableBall_of_amplitudeSynthesisMotion
    (target : RealTrigPolynomial) {n r : ℕ} (fixed : FixedParameters n r)
    (center : TrainableParameters n r) (radius kappa relativeError d : ℝ)
    (hkappa : 0 ≤ kappa) (hrelativeError : 0 ≤ relativeError)
    (hrelativeError_lt_one : relativeError < 1) (hn : n ≠ 0)
    (htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      kappa * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance fixed center f) f)
    (hresidual : ∀ parameters, trainableEuclideanDistance center parameters ≤ radius →
      ‖residualL2 fixed parameters target.continuous_eval -
        target.targetL2StarProjection (residualL2 fixed parameters target.continuous_eval)‖ ≤
      relativeError * ‖residualL2 fixed parameters target.continuous_eval‖)
    (hmotion : ∀ parameters, trainableEuclideanDistance center parameters ≤ radius →
      ‖normalizedOutputFeatureEuclideanSynthesis fixed center -
        normalizedOutputFeatureEuclideanSynthesis fixed parameters‖ ≤ d) :
    ProductTangentKernelEnergyLowerOnTrainableBall fixed center target.eval radius
      ((n : ℝ) *
        (2 * ((kappa * (1 - relativeError) ^ 2 - 2 * relativeError) - 2 * d))) := by
  apply target.productTangentKernelEnergyLowerOnTrainableBall_of_targetOperatorTransport
    fixed center radius kappa relativeError (2 * d) hkappa hrelativeError
    hrelativeError_lt_one hn htarget hresidual
  intro parameters hball
  exact (norm_sub_normalizedOutputFeatureCovariance_le_two_synthesis_motion
    hn fixed center parameters).trans
    (mul_le_mul_of_nonneg_left (hmotion parameters hball) (by norm_num))

#print axioms populationGradient_pl_of_targetCovariance_lower_relativeResidual_and_opNorm
#print axioms productTangentKernelEnergyLowerOnTrainableBall_of_targetOperatorTransport
#print axioms productTangentKernelEnergyLowerOnTrainableBall_of_amplitudeSynthesisMotion

end RealTrigPolynomial

end

end MMNNTrain
