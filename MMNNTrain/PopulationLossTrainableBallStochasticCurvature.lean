import MMNNTrain.PopulationLossDirectionalRegularity
import MMNNTrain.Paper.RegularityBall

/-!
# Stopped population-loss curvature from the initialized field events

The scheduled first-field, matrix-field, and row-fourth events provide
network regularity throughout the actual post-entry trainable ball.  This
module combines that stochastic bridge with the population-loss Hessian
identity, so the curvature estimate is stated directly on a moving candidate
line inside the stopped ball.
-/

namespace MMNNTrain

noncomputable section

/-- The scheduled full-entry and initialized-field events give this explicit
Jacobian coefficient on the trainable ball around the first post-entry state.
The amplitude-energy term accounts for movement of the output amplitudes
across the whole ball. -/
def stochasticPostEntryBallJacobianCap (n : ℕ) (D kickRadius ballRadius : ℝ) : ℝ :=
  Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
    (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
      (n : ℝ) * initializedPostEntryBallAmplitudeEnergy kickRadius ballRadius)))

/-- The scheduled full-entry and initialized-field events give this explicit
network-Hessian coefficient on the post-entry trainable ball. -/
def stochasticPostEntryBallNetworkHessianCap
    (n r : ℕ) (D kickRadius ballRadius : ℝ) : ℝ :=
  2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
    (postKickMatrixFieldGaussianGridThreshold n r D + 1 / (n : ℝ) +
      Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) *
        initializedPostEntryBallAmplitudeEnergy kickRadius ballRadius))

/--
On the literal analytic-core and scheduled regularity events, population-loss
curvature is bounded along every candidate line that remains in the stopped
post-entry ball and has loss at most `2 * E`.

The only stochastic hypotheses are the existing full-entry core event and
the scheduled first-field/matrix-field/row-fourth event.  In particular, the
moving hidden features and moving output amplitudes are controlled by the
whole-ball field estimates; no Hessian or curvature bound is assumed.
-/
theorem initializedPostEntry_populationLossLineSecondVariation_le_of_scheduledEvents
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius E : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n) (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htarget : target.coefficientSum ≤ (n : ℝ)) (hetaKickCap : etaKick ≤ 1)
    (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hcore : sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet
      scoreRadius residualFloor sourceRadius)
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
      rankScale D n)
    (hE : 0 ≤ E)
    (parameters direction : TrainableParameters n (logarithmicHiddenRank rankScale n))
    (timeSet : Set ℝ)
    (hball : ∀ t ∈ timeSet,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
          0)
        (parameterPerturb parameters direction t) ≤ ballRadius)
    (hloss : ∀ t ∈ timeSet,
      populationLoss (decodeInitialization sample).1
        (parameterPerturb parameters direction t) target.eval ≤ 2 * E) :
    ∀ t ∈ timeSet,
      populationLossLineSecondVariationAlong (decodeInitialization sample).1
        parameters direction target.eval t ≤
      populationLossDirectionalRegularityBound E
        (stochasticPostEntryBallJacobianCap n D
          (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n
            (logarithmicHiddenRank rankScale n) B A W)) ballRadius)
        (stochasticPostEntryBallNetworkHessianCap n (logarithmicHiddenRank rankScale n) D
          (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n
            (logarithmicHiddenRank rankScale n) B A W)) ballRadius) *
      trainableNormSq direction := by
  let r := logarithmicHiddenRank rankScale n
  let fixed := (decodeInitialization sample).1
  let center :=
    (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  let kickRadius := etaKick *
    Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  let J := stochasticPostEntryBallJacobianCap n D kickRadius ballRadius
  let Hf := stochasticPostEntryBallNetworkHessianCap n r D kickRadius ballRadius
  have hbounds := initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent
    target rankScale D B A W H coreRadius step epsilonNet scoreRadius residualFloor
      sourceRadius etaKick etaInfinity ballRadius hB hA hW hH0 hetaKick hballRadius
      hn hBcap hAcap hWcap hHcap hrank htarget hetaKickCap hballRadiusCap sample hcore hgood
  have hregularity : NetworkRegularityOnTrainableBall fixed center ballRadius J Hf := by
    intro p hp
    have hpBounds := hbounds p hp
    simpa only [fixed, center, r, kickRadius, J, Hf,
      stochasticPostEntryBallJacobianCap, stochasticPostEntryBallNetworkHessianCap] using
      hpBounds
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn1 : 0 ≤ (n : ℝ) + 1 := by positivity
  have hinv : 0 ≤ 1 / (n : ℝ) := div_nonneg (by norm_num) hn
  have hMatrixThreshold : 0 ≤ postKickMatrixFieldGaussianGridThreshold n r D :=
    postKickMatrixFieldGaussianGridThreshold_nonneg n r D
  have hHinner : 0 ≤ postKickMatrixFieldGaussianGridThreshold n r D + 1 / (n : ℝ) +
      Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) *
        initializedPostEntryBallAmplitudeEnergy kickRadius ballRadius) :=
    add_nonneg (add_nonneg hMatrixThreshold hinv) (Real.sqrt_nonneg _)
  have hHf : 0 ≤ Hf := by
    dsimp only [Hf, stochasticPostEntryBallNetworkHessianCap]
    exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (mul_nonneg hn1 hHinner)
  intro t ht
  have hcurvature := populationLossLineSecondVariationAlong_le_of_mem_regularityBall
    fixed center parameters direction target.continuous_eval ballRadius E J Hf t hE hJ hHf
      hregularity (hball t ht) (hloss t ht)
  simpa only [fixed, center, r, kickRadius, J, Hf,
    populationLossDirectionalRegularityBound] using hcurvature

#print axioms initializedPostEntry_populationLossLineSecondVariation_le_of_scheduledEvents

end

end MMNNTrain
