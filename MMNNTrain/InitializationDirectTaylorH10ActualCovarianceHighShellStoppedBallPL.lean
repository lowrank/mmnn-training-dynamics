import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceStoppedBallPL
import MMNNTrain.InitializationFullEntryPostEntryBallBridge
import MMNNTrain.InitializationPostKickDirectTaylorHighResidual
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The common direct-Taylor event for the actual covariance margin and the
projected-high residual shell.  The first component has four explicit failure
charges; the residual shell is one additional analytic tail to be estimated.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The direct-Taylor covariance event and projected-high residual shell in a
single stopped-ball event. -/
def initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent
    (target : RealTrigPolynomial) (n r M : ℕ)
    (B A W H strictTau covarianceHighRadius covarianceComplementRadius d : ℝ)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M B A W H strictTau
      covarianceHighRadius covarianceComplementRadius d ∩
    fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
      projectionHighRadius amplitudeRadius residualFloor

/-- On the direct covariance and projected-high shell, the covariance margin
gives a PL inequality throughout the declared post-entry ball. -/
theorem initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_ball_pl
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ)
    {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta radius : ℝ)
    (etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaKick : 0 ≤ etaKick n r expansion) (hradius : 0 ≤ radius)
    (hinitialBudget : projectionHighRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius)))
    (hmargin : 0 ≤ initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M strictTau z).2‖ ≤
        covarianceHighRadius)
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance
      ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
      parameters ≤ radius) :
    (n : ℝ) *
        (2 * ((initializationDirectTaylorH10ActualCovarianceMargin
          target n r B W covarianceHighRadius covarianceComplementRadius expansion d *
          (1 - beta) ^ 2 - 2 * beta) -
          2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius))) *
          populationLoss (decodeInitialization z).1 parameters target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  let eta := etaKick n r expansion
  let center := (initializedPopulationGradientRun target eta etaInfinity z).postEntryTrajectory 0
  let totalRadius := eta * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius
  rcases hz with ⟨hzcovariance, hzprojection⟩
  have hlower : z ∈ initializationFullEntryResidualL2LowerShellEvent
      target B A W H residualFloor :=
    ⟨hzprojection.1, hzprojection.2.2.2⟩
  have hinitial : z ∈ initialTargetProjectionRelativeResidualEvent target alpha :=
    fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      target B A W H delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha
      hH hW hn hdelta hsourceTau halpha hinitialBudget hzprojection
  have hfirst : trainableEuclideanDistance (decodeInitialization z).2 center ≤
      eta * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) := by
    dsimp only [center]
    exact fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
      target B A W H eta etaInfinity hB hA hW hetaKick z hlower.1
  have hballCenter : trainableEuclideanDistance center parameters ≤ radius := by
    simpa only [center, eta] using hball
  have hballInitial : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
      totalRadius := by
    calc
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
          trainableEuclideanDistance (decodeInitialization z).2 center +
            trainableEuclideanDistance center parameters :=
        trainableEuclideanDistance_triangle _ _ _
      _ ≤ totalRadius := by
        dsimp only [totalRadius]
        exact add_le_add hfirst hballCenter
  have hrelative :
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        beta * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖ := by
    apply initializationLowerShell_relativeTargetProjectionResidual_of_fullEntryCap
      target B A W H residualFloor totalRadius alpha beta hB hA hW halpha hbeta z hlower
    · change ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
          alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ at hinitial
      exact hinitial
    · simpa only [totalRadius, eta] using htransport
    · exact hballInitial
  apply initializationDirectTaylorH10ActualCovarianceGoodEvent_populationGradient_pl_on_ball
      target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
      hzcovariance hhighFull radius beta hW hradius hmargin hbeta hbeta_lt_one parameters
  · simpa only [center, eta, initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
      populationGradientTrajectory, learningRate_zero, Nat.zero_add] using hball
  · exact hrelative

/-- A lower bound for the four-charge covariance event and an upper residual
shell failure bound give the lower probability of their common stopped-ball event. -/
theorem measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau covarianceHighRadius covarianceComplementRadius d : ℝ)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    {covarianceFailure residualFailure : ℝ}
    (hcovariance : 1 - covarianceFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M B A W H strictTau
          covarianceHighRadius covarianceComplementRadius d))
    (hresidual :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H delta sourceTau
          projectionHighRadius amplitudeRadius residualFloor)ᶜ ≤ residualFailure) :
    1 - (covarianceFailure + residualFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let covariance := initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M
    B A W H strictTau covarianceHighRadius covarianceComplementRadius d
  let residual := fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H delta sourceTau
    projectionHighRadius amplitudeRadius residualFloor
  have hinter : (1 - covarianceFailure) - residualFailure ≤ μ.real (covariance ∩ residual) := by
    simpa only [compl_compl] using
      (measureReal_inter_compl_lower_of_measure_le μ covariance residualᶜ
        (by simpa only [μ, covariance] using hcovariance)
        (by simpa only [μ, residual] using hresidual))
  calc
    1 - (covarianceFailure + residualFailure) = (1 - covarianceFailure) - residualFailure := by
      ring
    _ ≤ μ.real (covariance ∩ residual) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor) := by rfl

/-- A measurable projected-high shell can be supplied by its lower probability
directly, rather than first constructing a separate complement-tail theorem. -/
theorem measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower_of_lower
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau covarianceHighRadius covarianceComplementRadius d : ℝ)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    {covarianceFailure residualFailure : ℝ}
    (hresidualMeasurable : MeasurableSet
      (fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor))
    (hcovariance : 1 - covarianceFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M B A W H strictTau
          covarianceHighRadius covarianceComplementRadius d))
    (hresidual : 1 - residualFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H delta sourceTau
          projectionHighRadius amplitudeRadius residualFloor)) :
    1 - (covarianceFailure + residualFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let residual := fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H delta sourceTau
    projectionHighRadius amplitudeRadius residualFloor
  have hsum : μ.real residual + μ.real residualᶜ = 1 := by
    simpa only [μ, residual] using probReal_add_probReal_compl hresidualMeasurable
  have hresidualComplement : μ.real residualᶜ ≤ residualFailure := by
    have hresidualLower : 1 - residualFailure ≤ μ.real residual := by
      simpa only [μ, residual] using hresidual
    linarith
  exact measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower
    target B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
    projectionHighRadius amplitudeRadius residualFloor
    (by simpa only [μ] using hcovariance) (by simpa only [μ, residual] using hresidualComplement)

end RealTrigPolynomial

end

end MMNNTrain
