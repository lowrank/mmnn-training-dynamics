import MMNNTrain.Model.Calculus.PopulationLossTrainableBallGaussianFieldBridge
import MMNNTrain.Model.Calculus.PopulationLossTrainableBallRegularity
import MMNNTrain.Dynamics.Schedules.Schedule

/-!
# Ballwise regularity from initialized Gaussian-field caps

Uniform phase-moment and matrix-field caps on a trainable ball turn the
candidate-line Gaussian Hessian estimate into a pointwise network-Hessian
bound throughout that ball. The row-energy/output caps separately supply the
Jacobian estimate. The scalar step-size stability margin remains an explicit
condition; stochastic event bounds cannot imply it by themselves.
-/

namespace MMNNTrain

noncomputable section

/-- The network-Hessian coefficient supplied by the Gaussian-field bridge. -/
def initializedGaussianFieldBallHessianCap (n : ℕ)
    (beta gamma matrixCap radius : ℝ) : ℝ :=
  2 * Real.sqrt beta + ((n : ℝ) + 1) * matrixCap + radius * Real.sqrt gamma

/-- Uniform initialized phase-moment and matrix-field caps, together with the
full-entry row-energy and center-amplitude caps, establish regularity on the
entire trainable ball. The phase/matrix hypotheses are the stochastic event
inputs and are deliberately kept explicit.
-/
theorem networkRegularityOnTrainableBall_of_initializedGaussianFieldCaps
    {n r : ℕ} (fixed : FixedParameters n r) (center : TrainableParameters n r)
    (radius centerOutputCap rowEnergy beta gamma matrixCap : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hmatrixCap : 0 ≤ matrixCap)
    (houtput : ∀ k, |center.outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hphaseSq : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 2) ≤
        beta * trainableNormSq direction)
    (hphaseFourth : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 4) ≤
        gamma * trainableNormSq direction ^ 2)
    (hmatrix : ∀ parameters, trainableEuclideanDistance center parameters ≤ radius →
      ∀ direction x,
        |initializedMatrixFieldQuadratic fixed.outerWeight fixed.outerBias
          (hiddenCurve fixed parameters x)
          (fun i ↦ hiddenDirectionalVariation fixed direction i x)
          parameters.outputAmplitude| ≤
          matrixCap * ∑ i, hiddenDirectionalVariation fixed direction i x ^ 2) :
    NetworkRegularityOnTrainableBall fixed center radius
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) := by
  intro parameters hball
  let J := trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy
  let H := initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius
  have hcoarse := networkRegularityOnTrainableBall_of_outputCap_rowEnergy
    fixed center radius centerOutputCap rowEnergy hradius hcenterCap houtput hrow
  have hpoint : PointwiseNetworkHessianBound fixed parameters H := by
    intro direction x
    have hdisplacement : |(0 : ℝ)| *
        Real.sqrt (∑ k, direction.outputAmplitude k ^ 2) ≤ radius := by
      simpa using hradius
    have hfield := abs_networkSecondVariationAlong_le_of_initializedMatrixField
      fixed parameters direction 0 x beta gamma matrixCap radius hbeta hgamma hmatrixCap
      (hphaseSq direction x) (hphaseFourth direction x) hdisplacement (by
        simpa only [parameterPerturb_zero] using hmatrix parameters hball direction x)
    simpa only [H, initializedGaussianFieldBallHessianCap] using hfield
  change NetworkJacobianEnergyBound fixed parameters J ∧
    PointwiseNetworkHessianBound fixed parameters H
  exact ⟨(hcoarse parameters hball).1, hpoint⟩

/-- Outer-row energy already controls both phase moments needed by the
Gaussian-field bridge. This packages those deterministic bounds so the only
non-deterministic field input is the initialized matrix-field cap. -/
theorem networkRegularityOnTrainableBall_of_initializedMatrixFieldRowEnergyCaps
    {n r : ℕ} (fixed : FixedParameters n r) (center : TrainableParameters n r)
    (radius centerOutputCap rowEnergy matrixCap : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (hrowEnergyNonneg : 0 ≤ rowEnergy) (hmatrixCap : 0 ≤ matrixCap)
    (houtput : ∀ k, |center.outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hmatrix : ∀ parameters,
      trainableEuclideanDistance center parameters ≤ radius →
      ∀ direction x,
        |initializedMatrixFieldQuadratic fixed.outerWeight fixed.outerBias
          (hiddenCurve fixed parameters x)
          (fun i ↦ hiddenDirectionalVariation fixed direction i x)
          parameters.outputAmplitude| ≤
          matrixCap * ∑ i, hiddenDirectionalVariation fixed direction i x ^ 2) :
    NetworkRegularityOnTrainableBall fixed center radius
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (initializedGaussianFieldBallHessianCap n
        ((n : ℝ) * ((n : ℝ) + 1) * rowEnergy)
        ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * rowEnergy ^ 2)
        matrixCap radius) := by
  let beta := (n : ℝ) * ((n : ℝ) + 1) * rowEnergy
  let gamma := (n : ℝ) * ((n : ℝ) + 1) ^ 2 * rowEnergy ^ 2
  have hbeta : 0 ≤ beta := by
    dsimp only [beta]
    positivity
  have hgamma : 0 ≤ gamma := by
    dsimp only [gamma]
    positivity
  have hphaseSq : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 2) ≤
        beta * trainableNormSq direction := by
    intro direction x
    dsimp only [beta]
    exact outerPhaseDirectionalVariation_sq_sum_le_of_rowEnergy fixed direction x
      rowEnergy hrowEnergyNonneg hrow
  have hphaseFourth : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 4) ≤
        gamma * trainableNormSq direction ^ 2 := by
    intro direction x
    dsimp only [gamma]
    exact outerPhaseDirectionalVariation_fourth_sum_le_of_rowEnergy fixed direction x
      rowEnergy hrowEnergyNonneg hrow
  simpa only [beta, gamma] using
    networkRegularityOnTrainableBall_of_initializedGaussianFieldCaps fixed center radius
      centerOutputCap rowEnergy beta gamma matrixCap hradius hcenterCap hbeta hgamma
      hmatrixCap houtput hrow hphaseSq hphaseFourth hmatrix

/-- The Gaussian-field ball caps give the candidate-line loss-curvature
estimate with the sharper initialized-field Hessian coefficient. `hstable`
is the independent scalar margin needed by a descent argument.
-/
theorem populationLossLineSecondVariationAlong_le_of_initializedGaussianFieldCaps
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target)
    (radius centerOutputCap rowEnergy beta gamma matrixCap E t : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hmatrixCap : 0 ≤ matrixCap)
    (houtput : ∀ k, |center.outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hphaseSq : ∀ d x,
      (∑ k, outerPhaseDirectionalVariation fixed d k x ^ 2) ≤
        beta * trainableNormSq d)
    (hphaseFourth : ∀ d x,
      (∑ k, outerPhaseDirectionalVariation fixed d k x ^ 4) ≤
        gamma * trainableNormSq d ^ 2)
    (hmatrix : ∀ p, trainableEuclideanDistance center p ≤ radius →
      ∀ d x,
        |initializedMatrixFieldQuadratic fixed.outerWeight fixed.outerBias
          (hiddenCurve fixed p x) (fun i ↦ hiddenDirectionalVariation fixed d i x)
          p.outputAmplitude| ≤
          matrixCap * ∑ i, hiddenDirectionalVariation fixed d i x ^ 2)
    (hE : 0 ≤ E)
    (hball : trainableEuclideanDistance center
      (parameterPerturb parameters direction t) ≤ radius)
    (hloss : populationLoss fixed (parameterPerturb parameters direction t) target ≤ 2 * E) :
    populationLossLineSecondVariationAlong fixed parameters direction target t ≤
      populationLossDirectionalRegularityBound E
        (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
        (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) *
      trainableNormSq direction := by
  have hregularity := networkRegularityOnTrainableBall_of_initializedGaussianFieldCaps
    fixed center radius centerOutputCap rowEnergy beta gamma matrixCap hradius hcenterCap
    hbeta hgamma hmatrixCap houtput hrow hphaseSq hphaseFourth hmatrix
  have hJ : 0 ≤ trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy :=
    Real.sqrt_nonneg _
  have hH : 0 ≤ initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius := by
    dsimp [initializedGaussianFieldBallHessianCap]
    positivity
  exact populationLossLineSecondVariationAlong_le_of_mem_regularityBall
    fixed center parameters direction htarget radius E
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) t
      hE hJ hH hregularity hball hloss

/-- A once-per-run scalar margin gives the corresponding per-step Gaussian
field stability bound because the scheduled learning rate is at most
`2 * etaInfinity`. This does not assert that the scalar margin follows from
the stochastic caps.
-/
theorem learningRate_mul_initializedGaussianFieldCurvature_le_one
    (n : ℕ) (etaKick etaInfinity E J beta gamma matrixCap radius : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (_hE : 0 ≤ E) (_hJ : 0 ≤ J) (_hbeta : 0 ≤ beta) (_hgamma : 0 ≤ gamma)
    (hmatrixCap : 0 ≤ matrixCap) (hradius : 0 ≤ radius)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E J
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) ≤ 1) :
    ∀ t, learningRate etaKick etaInfinity (t + 1) *
      populationLossDirectionalRegularityBound E J
        (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) ≤ 1 := by
  have hH : 0 ≤ initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius := by
    dsimp [initializedGaussianFieldBallHessianCap]
    positivity
  have hC : 0 ≤ populationLossDirectionalRegularityBound E J
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) :=
    populationLossDirectionalRegularityBound_nonneg E J _ hH
  intro t
  exact learningRate_mul_le_one_of_twiceInfinity_mul_le_one
    (Nat.succ_le_succ (Nat.zero_le t)) hInfinity hKick hC hstable

#print axioms networkRegularityOnTrainableBall_of_initializedGaussianFieldCaps
#print axioms populationLossLineSecondVariationAlong_le_of_initializedGaussianFieldCaps
#print axioms learningRate_mul_initializedGaussianFieldCurvature_le_one

end

end MMNNTrain
