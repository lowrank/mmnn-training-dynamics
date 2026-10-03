import MMNNTrain.Model.Calculus.PopulationLossTrainableBallInitializedCandidateBridge
import MMNNTrain.Dynamics.Descent.CandidateStepMargin

/-!
# Jacobian energy supplies the initialized candidate-step margin

The population gradient is the residual paired with the network Jacobian.
Young's inequality and the Jacobian-energy bound control its squared norm by
twice the loss times the squared Jacobian coefficient.
-/

namespace MMNNTrain

open Set MeasureTheory

noncomputable section

/-- A positive `L²` Jacobian bound controls the population-gradient norm. -/
theorem trainableNormSq_populationGradient_le_two_mul_jacobianEnergyBound_mul_loss
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (J : ℝ) (hJ : 0 < J)
    (hjacobian : NetworkJacobianEnergyBound fixed parameters J) :
    trainableNormSq (populationGradient fixed parameters target) ≤
      2 * J ^ 2 * populationLoss fixed parameters target := by
  let gradient := populationGradient fixed parameters target
  let q := trainableNormSq gradient
  let residualFn := residual fixed parameters target
  let tangentFn := networkFirstVariation fixed parameters gradient
  have hJsq : 0 < J ^ 2 := sq_pos_of_pos hJ
  have hpoint (x : ℝ) :
      residualFn x * tangentFn x ≤
        (J ^ 2 * residualFn x ^ 2 + tangentFn x ^ 2 / J ^ 2) / 2 := by
    have hfrac : 2 * residualFn x * tangentFn x - J ^ 2 * residualFn x ^ 2 ≤
        tangentFn x ^ 2 / J ^ 2 := by
      apply (le_div_iff₀ hJsq).mpr
      nlinarith [sq_nonneg (J ^ 2 * residualFn x - tangentFn x)]
    nlinarith
  have hleft : Integrable (fun x ↦ residualFn x * tangentFn x)
      normalizedIntervalMeasure := by
    simpa only [residualFn, tangentFn] using
      integrable_residual_mul_networkFirstVariation_normalizedIntervalMeasure
        fixed parameters gradient htarget
  have hresidualSq : Integrable (fun x ↦ residualFn x ^ 2)
      normalizedIntervalMeasure := by
    simpa only [residualFn] using
      integrable_residual_sq_normalizedIntervalMeasure fixed parameters htarget
  have htangentSq : Integrable (fun x ↦ tangentFn x ^ 2)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact ((continuous_networkFirstVariation fixed parameters gradient).pow 2)
      |>.integrableOn_Icc |>.smul_measure (by norm_num)
  have hmajorant : Integrable (fun x ↦
      (J ^ 2 * residualFn x ^ 2 + tangentFn x ^ 2 / J ^ 2) / 2)
      normalizedIntervalMeasure := by
    exact ((hresidualSq.const_mul (J ^ 2)).add
      (htangentSq.div_const (J ^ 2))).div_const 2
  have hbound := integral_mono hleft hmajorant hpoint
  have hgradient : q = ∫ x, residualFn x * tangentFn x
      ∂normalizedIntervalMeasure := by
    simpa only [q, gradient, trainableNormSq, residualFn, tangentFn] using
      trainableInner_populationGradient fixed parameters gradient htarget
  have hresidual : ∫ x, residualFn x ^ 2 ∂normalizedIntervalMeasure =
      2 * populationLoss fixed parameters target := by
    dsimp only [residualFn, populationLoss, populationNormSq]
    ring
  have htangent : ∫ x, tangentFn x ^ 2 ∂normalizedIntervalMeasure ≤ J ^ 2 * q := by
    simpa only [NetworkJacobianEnergyBound, populationNormSq, tangentFn, q, gradient]
      using hjacobian gradient
  have hcombined : q ≤
      (J ^ 2 * (2 * populationLoss fixed parameters target) +
        (J ^ 2 * q) / J ^ 2) / 2 := by
    calc
      q = (∫ x, residualFn x * tangentFn x ∂normalizedIntervalMeasure) := hgradient
      _ ≤
          ∫ x, (J ^ 2 * residualFn x ^ 2 + tangentFn x ^ 2 / J ^ 2) / 2
            ∂normalizedIntervalMeasure := hbound
      _ = (J ^ 2 * (∫ x, residualFn x ^ 2 ∂normalizedIntervalMeasure) +
            (∫ x, tangentFn x ^ 2 ∂normalizedIntervalMeasure) / J ^ 2) / 2 := by
        rw [integral_div, integral_add (hresidualSq.const_mul (J ^ 2))
          (htangentSq.div_const (J ^ 2)), integral_const_mul, integral_div]
      _ ≤ (J ^ 2 * (2 * populationLoss fixed parameters target) +
            (J ^ 2 * q) / J ^ 2) / 2 := by
        rw [hresidual]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact add_le_add_right (div_le_div_of_nonneg_right htangent hJsq.le) _
  have hcancel : (J ^ 2 * q) / J ^ 2 = q := mul_div_cancel_left₀ q hJsq.ne'
  rw [hcancel] at hcombined
  linarith

/-- The explicit ball Jacobian cap and a loss bound provide the complete-step
movement estimate under one scalar squared-radius inequality. -/
theorem initializedPopulationGradientRun_stepDistance_le_of_ballJacobianCap
    (target : RealTrigPolynomial) {n r : ℕ}
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ) (t : ℕ)
    (E acceptedRadius stepRadius radius centerOutputCap rowEnergy : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hcenterCap : 0 ≤ centerOutputCap) (hstepRadius : 0 ≤ stepRadius)
    (houtput : ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0).outputAmplitude k| ≤
        centerOutputCap)
    (hrow : ∀ k, (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hscalar : 4 * etaInfinity ^ 2 *
      (2 * trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy ^ 2 * E) ≤
        stepRadius ^ 2)
    (haccepted : initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤
      acceptedRadius)
    (hloss : initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E) :
    trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        (t + 1)) ≤ stepRadius := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let fixed := (decodeInitialization z).1
  let center := run.postEntryTrajectory 0
  let parameters := run.postEntryTrajectory t
  let J := trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy
  have hacceptedRadius : 0 ≤ acceptedRadius :=
    (show 0 ≤ trainableEuclideanDistance center parameters by
      unfold trainableEuclideanDistance
      exact dist_nonneg).trans (by
        simpa only [center, parameters, run, initializedMMNNPostEntryDistance] using haccepted)
  have hradius : 0 ≤ radius := by linarith
  have hball : trainableEuclideanDistance center parameters ≤ radius := by
    have hbase : trainableEuclideanDistance center parameters ≤ acceptedRadius := by
      simpa only [center, parameters, run, initializedMMNNPostEntryDistance] using haccepted
    linarith
  have hJ : 0 < J := by
    dsimp only [J, trainableBallJacobianCap]
    exact Real.sqrt_pos.2 (by positivity)
  have hregularity := networkRegularityOnTrainableBall_of_outputCap_rowEnergy
    fixed center radius centerOutputCap rowEnergy hradius hcenterCap
      (by simpa only [center, run] using houtput)
      (by simpa only [fixed] using hrow)
  have hjacobian : NetworkJacobianEnergyBound fixed parameters J :=
    (hregularity parameters hball).1
  have hgradient : trainableNormSq
      (populationGradient fixed parameters target.eval) ≤ 2 * J ^ 2 * E := by
    calc
      trainableNormSq (populationGradient fixed parameters target.eval) ≤
          2 * J ^ 2 * populationLoss fixed parameters target.eval :=
        trainableNormSq_populationGradient_le_two_mul_jacobianEnergyBound_mul_loss
          fixed parameters target.continuous_eval J hJ hjacobian
      _ ≤ 2 * J ^ 2 * E := by
        apply mul_le_mul_of_nonneg_left
        · change populationLoss fixed parameters target.eval ≤ E at hloss
          exact hloss
        · positivity
  have hstep := run.postEntry_stepDistance_le_of_gradientNormSq_margin t
    (2 * J ^ 2 * E) stepRadius hInfinity hKick
    (by change trainableNormSq (populationGradient fixed parameters target.eval) ≤
        2 * J ^ 2 * E
        exact hgradient)
    (by
      change 4 * etaInfinity ^ 2 * (2 * J ^ 2 * E) ≤ stepRadius ^ 2
      simpa only [J] using hscalar) hstepRadius
  simpa only [run] using hstep

/-- Uniform scheduled Gaussian-field bounds and scalar margins provide the
first-exit loss cap and half-descent step at every accepted iterate. The
complete movement bound is derived from the Jacobian energy estimate. -/
theorem initializedPopulationGradientRun_goodEvent_halfDescent_of_gaussianFieldCaps_and_scalarMargin
    (target : RealTrigPolynomial) {n r : ℕ}
    (good : Set (InitializationCoordinate n r → ℝ))
    (etaKick etaInfinity E acceptedRadius stepRadius radius centerOutputCap rowEnergy
      beta gamma matrixCap : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hE : 0 < E) (hcenterCap : 0 ≤ centerOutputCap)
    (hstepRadius : 0 ≤ stepRadius)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hmatrixCap : 0 ≤ matrixCap)
    (houtput : ∀ z ∈ good, ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ z ∈ good, ∀ k,
      (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hphaseSq : ∀ z ∈ good, ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 2) ≤
        beta * trainableNormSq direction)
    (hphaseFourth : ∀ z ∈ good, ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 4) ≤
        gamma * trainableNormSq direction ^ 2)
    (hmatrix : ∀ z ∈ good, ∀ p, trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0) p ≤ radius →
      ∀ direction x,
        |initializedMatrixFieldQuadratic (decodeInitialization z).1.outerWeight
          (decodeInitialization z).1.outerBias (hiddenCurve (decodeInitialization z).1 p x)
          (fun i ↦ hiddenDirectionalVariation (decodeInitialization z).1 direction i x)
          p.outputAmplitude| ≤
          matrixCap * ∑ i, hiddenDirectionalVariation (decodeInitialization z).1 direction i x ^ 2)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hscalar : 4 * etaInfinity ^ 2 *
      (2 * trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy ^ 2 * E) ≤
        stepRadius ^ 2)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) ≤ 1) :
    ∀ z ∈ good, ∀ t : ℕ,
      initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ acceptedRadius →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E →
      (∀ u ∈ Icc (-learningRate etaKick etaInfinity (t + 1)) 0,
        populationLoss (decodeInitialization z).1
          (parameterPerturb
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            (populationGradient (decodeInitialization z).1
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
                t) target.eval) u) target.eval ≤ 2 * E) ∧
      initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
          learningRate etaKick etaInfinity (t + 1) / 2 *
            initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
  intro z hz t haccepted hloss
  have hstep := initializedPopulationGradientRun_stepDistance_le_of_ballJacobianCap
    target etaKick etaInfinity z t E acceptedRadius stepRadius radius centerOutputCap rowEnergy
      hInfinity hKick hcenterCap hstepRadius (houtput z hz) (hrow z hz) hmargin hscalar
      haccepted hloss
  exact initializedPopulationGradientRun_step_halfDescent_of_gaussianFieldCaps
    target etaKick etaInfinity z t E acceptedRadius stepRadius radius centerOutputCap rowEnergy
      beta gamma matrixCap hInfinity hKick hE hcenterCap hstepRadius hbeta hgamma hmatrixCap
      (houtput z hz) (hrow z hz) (hphaseSq z hz) (hphaseFourth z hz)
      (fun p hp direction x ↦ hmatrix z hz p hp direction x) hmargin hstable hstep
      haccepted hloss

#print axioms
  initializedPopulationGradientRun_goodEvent_halfDescent_of_gaussianFieldCaps_and_scalarMargin

/-- Good-event directional regularity with the complete-step bound derived
from explicit Jacobian energy, loss, and a scalar movement margin. -/
theorem initializedPopulationGradientRun_goodEvent_directionalRegularity_of_ballCaps_and_scalarMargin
    (target : RealTrigPolynomial) {n r : ℕ}
    (good : Set (InitializationCoordinate n r → ℝ))
    (etaKick etaInfinity nmu epsilon E acceptedRadius stepRadius radius
      centerOutputCap rowEnergy : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hE : 0 < E) (hcenterCap : 0 ≤ centerOutputCap)
    (hstepRadius : 0 ≤ stepRadius)
    (houtput : ∀ z ∈ good, ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0).outputAmplitude k| ≤
        centerOutputCap)
    (hrow : ∀ z ∈ good, ∀ k,
      (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hscalar : 4 * etaInfinity ^ 2 *
      (2 * trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy ^ 2 * E) ≤
        stepRadius ^ 2)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) ≤ 1) :
    ∀ z ∈ good,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ acceptedRadius →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E →
        ∀ u ∈ Icc (-learningRate etaKick etaInfinity (t + 1)) 0,
          populationLossLineSecondVariationAlong (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            (populationGradient (decodeInitialization z).1
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
              target.eval) target.eval u ≤
            populationLossDirectionalRegularityBound E
              (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
              (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) *
              trainableNormSq (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
                target.eval) := by
  apply initializedPopulationGradientRun_goodEvent_directionalRegularity_of_ballCaps
    target good etaKick etaInfinity nmu epsilon E acceptedRadius stepRadius radius
      centerOutputCap rowEnergy hInfinity hKick hE hcenterCap hstepRadius
      houtput hrow hmargin hstable
  intro z hz t _ haccepted hloss
  exact initializedPopulationGradientRun_stepDistance_le_of_ballJacobianCap
    target etaKick etaInfinity z t E acceptedRadius stepRadius radius
      centerOutputCap rowEnergy hInfinity hKick hcenterCap hstepRadius
      (houtput z hz) (hrow z hz) hmargin hscalar haccepted hloss

end

end MMNNTrain
