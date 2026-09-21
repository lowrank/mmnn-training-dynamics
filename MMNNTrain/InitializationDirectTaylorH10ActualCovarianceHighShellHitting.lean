import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellScheduledTail
import MMNNTrain.InitializationFullEntryManuscriptBudgetPrefix
import MMNNTrain.InitializationFullEntryManuscriptBudgetSchedule
import MMNNTrain.InitializationFullEntryPostEntryEnergy
import MMNNTrain.InitializationPaperStoppedRadiusBudget
import MMNNTrain.InitializedStoppedRegionCertificate

/-!
Finite paper-horizon closure of the actual direct-Taylor `H^10` covariance
route.  The pre-existing manuscript stopped-prefix induction supplies literal
candidate containment; the new actual-covariance PL field supplies its local
gradient lower bound.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The direct-Taylor actual-covariance high-shell event reaches the paper
first-hitting conclusion once the common finite stopped-prefix scalar budget
is available. -/
theorem initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_captureBy_paperHorizon
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ)
    {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity E rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hrho : 0 ≤ rho) (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon)
    (hinitialBudget : projectionHighRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * rho / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * rho / 4)))
    (hmargin : 0 ≤ initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d)
    (hplScale : nmu ≤ initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d beta (3 * rho / 4))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M strictTau z).2‖ ≤
        covarianceHighRadius)
    (hentryUpper : initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E)
    (hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hstepMargin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
          rho * E) ≤
        (rho / 10) ^ 2)
    (hstable : ∀ t < initializedMMNNPaperHorizon target (etaKick n r expansion)
      etaInfinity nmu epsilon z,
      learningRate (etaKick n r expansion) etaInfinity (t + 1) *
        populationLossLineUniformCurvatureQuadraticConstant n
          (B + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
            (n : ℝ) *
              (A + (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
            target.coefficientSum)
          (A + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
          ((r : ℝ) * W ^ 2) ≤ 1) :
    HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z) := by
  apply initializedMMNNPostEntry_captureBy_paperHorizon_of_local_stoppedRegion_and_entry
    target (etaKick n r expansion) etaInfinity nmu epsilon z E (3 * rho / 4)
    hetaInfinity hetaInfinity_lt_kick hnmu hrate hepsilon hentryUpper
  · linarith
  · exact hbudget
  · right
    let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
    have hzeroBall : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory 0) ≤ 3 * rho / 4 := by
      simp [trainableEuclideanDistance]
      linarith
    have hzero := initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_ball_pl
      target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
      delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta (3 * rho / 4)
      etaInfinity hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      (hetaInfinity.le.trans hetaInfinity_lt_kick.le) (by linarith)
      hinitialBudget htransport hmargin hz hhighFull (run.postEntryTrajectory 0)
      (by simpa only [run] using hzeroBall)
    have hlossNonneg : 0 ≤ initializedMMNNPostEntryLoss
        target (etaKick n r expansion) etaInfinity z 0 :=
      initializedMMNNPostEntryLoss_nonneg target (etaKick n r expansion) etaInfinity z 0
    have hscale := mul_le_mul_of_nonneg_right hplScale hlossNonneg
    have hzero' :
        initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant target n r B W
          covarianceHighRadius covarianceComplementRadius expansion d beta (3 * rho / 4) *
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
      simpa only [initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant,
        initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq, run,
        initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
        ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
        populationLossTrace, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        learningRate_zero, populationGradientTrajectory] using hzero
    exact hscale.trans hzero'
  · intro t ht _ _
    exact fullEntryManuscriptBudgetPrefix target B A W H (etaKick n r expansion) etaInfinity E rho
      hB hA hW hetaInfinity hetaInfinity_lt_kick z hz.1.1.1.1
      (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z)
      hentryUpper hrho hbudget hstepMargin hstable t ht
  · intro t _ hdistance _
    let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
    have hball : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory (t + 1)) ≤ 3 * rho / 4 := by
      simpa only [run, initializedMMNNPostEntryDistance] using hdistance
    have hpl := initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_ball_pl
      target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
      delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta (3 * rho / 4)
      etaInfinity hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      (hetaInfinity.le.trans hetaInfinity_lt_kick.le) (by linarith)
      hinitialBudget htransport hmargin hz hhighFull (run.postEntryTrajectory (t + 1))
      (by simpa only [run] using hball)
    have hlossNonneg : 0 ≤ initializedMMNNPostEntryLoss
        target (etaKick n r expansion) etaInfinity z (t + 1) :=
      initializedMMNNPostEntryLoss_nonneg target (etaKick n r expansion) etaInfinity z (t + 1)
    have hscale := mul_le_mul_of_nonneg_right hplScale hlossNonneg
    have hpl' :
        initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant target n r B W
          covarianceHighRadius covarianceComplementRadius expansion d beta (3 * rho / 4) *
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z
          (t + 1) := by
      simpa only [initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant,
        initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq, run,
        initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
        ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
        populationLossTrace, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        learningRate_zero, populationGradientTrajectory] using hpl
    exact hscale.trans hpl'

/-- The direct-Taylor actual-covariance high-shell supplies geometric decay on
the nontrivial branch of the same finite stopped prefix used for capture. -/
theorem initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_exponential_bound
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ)
    {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity E rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hrho : 0 ≤ rho) (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hinitialBudget : projectionHighRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * rho / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * rho / 4)))
    (hmargin : 0 ≤ initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d)
    (hplScale : nmu ≤ initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d beta (3 * rho / 4))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M strictTau z).2‖ ≤
        covarianceHighRadius)
    (hentryUpper : initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E)
    (hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hstepMargin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
          rho * E) ≤
        (rho / 10) ^ 2)
    (hstable : ∀ t < initializedMMNNPaperHorizon target (etaKick n r expansion)
      etaInfinity nmu epsilon z,
      learningRate (etaKick n r expansion) etaInfinity (t + 1) *
        populationLossLineUniformCurvatureQuadraticConstant n
          (B + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
            (n : ℝ) *
              (A + (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
            target.coefficientSum)
          (A + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
          ((r : ℝ) * W ^ 2) ≤ 1)
    (hentryAbove : epsilon <
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0)
    {t : ℕ} (ht : t ≤
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z) :
    initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z t ≤
      Real.exp (-(etaInfinity * nmu / 2) * (t : ℝ)) *
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 := by
  apply initializedMMNNPostEntry_exponential_bound_of_local_stoppedRegion_and_entry
    target (etaKick n r expansion) etaInfinity nmu epsilon z E (3 * rho / 4)
    hetaInfinity hetaInfinity_lt_kick hnmu.le hrate hentryUpper
    (by linarith) hbudget
  · right
    let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
    have hzeroBall : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory 0) ≤ 3 * rho / 4 := by
      simp [trainableEuclideanDistance]
      linarith
    have hzero := initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_ball_pl
      target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
      delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta (3 * rho / 4)
      etaInfinity hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      (hetaInfinity.le.trans hetaInfinity_lt_kick.le) (by linarith)
      hinitialBudget htransport hmargin hz hhighFull (run.postEntryTrajectory 0)
      (by simpa only [run] using hzeroBall)
    have hlossNonneg : 0 ≤ initializedMMNNPostEntryLoss
        target (etaKick n r expansion) etaInfinity z 0 :=
      initializedMMNNPostEntryLoss_nonneg target (etaKick n r expansion) etaInfinity z 0
    have hscale := mul_le_mul_of_nonneg_right hplScale hlossNonneg
    have hzero' :
        initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant target n r B W
          covarianceHighRadius covarianceComplementRadius expansion d beta (3 * rho / 4) *
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
      simpa only [initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant,
        initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq, run,
        initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
        ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
        populationLossTrace, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        learningRate_zero, populationGradientTrajectory] using hzero
    exact hscale.trans hzero'
  · intro s hs _ _
    exact fullEntryManuscriptBudgetPrefix target B A W H (etaKick n r expansion) etaInfinity E rho
      hB hA hW hetaInfinity hetaInfinity_lt_kick z hz.1.1.1.1
      (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z)
      hentryUpper hrho hbudget hstepMargin hstable s hs
  · intro s _ hdistance _
    let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
    have hball : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory (s + 1)) ≤ 3 * rho / 4 := by
      simpa only [run, initializedMMNNPostEntryDistance] using hdistance
    have hpl := initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_ball_pl
      target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
      delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta (3 * rho / 4)
      etaInfinity hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      (hetaInfinity.le.trans hetaInfinity_lt_kick.le) (by linarith)
      hinitialBudget htransport hmargin hz hhighFull (run.postEntryTrajectory (s + 1))
      (by simpa only [run] using hball)
    have hlossNonneg : 0 ≤ initializedMMNNPostEntryLoss
        target (etaKick n r expansion) etaInfinity z (s + 1) :=
      initializedMMNNPostEntryLoss_nonneg target (etaKick n r expansion) etaInfinity z (s + 1)
    have hscale := mul_le_mul_of_nonneg_right hplScale hlossNonneg
    have hpl' :
        initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant target n r B W
          covarianceHighRadius covarianceComplementRadius expansion d beta (3 * rho / 4) *
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z (s + 1) ≤
        initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z
          (s + 1) := by
      simpa only [initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant,
        initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq, run,
        initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
        ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
        populationLossTrace, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        learningRate_zero, populationGradientTrajectory] using hpl
    exact hscale.trans hpl'
  · exact hentryAbove
  · exact ht

/-- The canonical full-entry energy and stopped radius discharge the finite
prefix containment part of the direct-Taylor actual-covariance route. -/
theorem initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_canonicalHitting
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ)
    {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hfirstKick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (hbudgetStep : etaInfinity * nmu ≤ 1 / 4)
    (hbudgetLog : 1 / 2 ≤ Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon))
    (hinitialBudget : projectionHighRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4)))
    (hmargin : 0 ≤ initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d)
    (hplScale : nmu ≤ initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d beta
        (3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4))
    (hstepMargin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W (etaKick n r expansion)
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) *
          fullEntryPostEntryEnergyCap target n B A) ≤
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 10) ^ 2)
    (hstable : 2 * etaInfinity *
      initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature
        target n r B A W expansion
          (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) ≤ 1)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M strictTau z).2‖ ≤
        covarianceHighRadius) :
    HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z) := by
  let E := fullEntryPostEntryEnergyCap target n B A
  let rho := paperStoppedRadius E epsilon nmu
  by_cases hcaptured : initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      epsilon
  · exact ⟨0, Nat.zero_le _, hcaptured⟩
  have hzFull : z ∈ fullEntryEvent n r B A W H := hz.1.1.1.1
  have hentryUpper : initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      E := by
    dsimp only [E]
    exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
      target B A W H (etaKick n r expansion) etaInfinity hB hA hW hetaInfinity
        hetaInfinity_lt_kick z hzFull hfirstKick
  have hentryAbove : epsilon <
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 :=
    lt_of_not_ge hcaptured
  have henergy : 0 < E :=
    lt_of_lt_of_le (lt_trans hepsilon hentryAbove) hentryUpper
  have hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2 := by
    exact initializedMMNNPaperHorizon_budget_of_entry_le_and_paperStoppedRadius
      target (etaKick n r expansion) etaInfinity E nmu epsilon z hentryUpper
        hentryAbove henergy hepsilon hetaInfinity hnmu hbudgetStep
          (by simpa only [E] using hbudgetLog)
  have hrho : 0 ≤ rho := paperStoppedRadius_nonneg E epsilon nmu
  have hstepMargin' : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
          rho * E) ≤
        (rho / 10) ^ 2 := by
    apply fullEntryEvent_candidateMargin_of_postEntryTangentCap
      target B A W H (etaKick n r expansion) etaInfinity E rho hB hA hW hetaInfinity
        hetaInfinity_lt_kick z hzFull (by positivity) hrho
    simpa only [E, rho] using hstepMargin
  apply initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_captureBy_paperHorizon
    target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
    delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta etaInfinity E rho
      nmu epsilon
    hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity hetaInfinity_lt_kick
    hrho hnmu hrate hepsilon
  · simpa only [E, rho] using hinitialBudget
  · simpa only [E, rho] using htransport
  · exact hmargin
  · simpa only [E, rho] using hplScale
  · exact hz
  · exact hhighFull
  · exact hentryUpper
  · exact hbudget
  · exact hstepMargin'
  · intro t ht
    simpa only [initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature, E, rho]
      using
      (fullEntryManuscriptBudgetCurvatureSchedule
        (n := n) (r := r) target B A W (etaKick n r expansion) etaInfinity rho hB hA hetaInfinity
          hetaInfinity_lt_kick hrho hstable) t

/-- The canonical full-entry energy and stopped radius also give the
manuscript's geometric bound on the nontrivial direct-Taylor high-shell
branch. -/
theorem initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_canonicalExponential
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ)
    {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hfirstKick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (hbudgetStep : etaInfinity * nmu ≤ 1 / 4)
    (hbudgetLog : 1 / 2 ≤ Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon))
    (hinitialBudget : projectionHighRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4)))
    (hmargin : 0 ≤ initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d)
    (hplScale : nmu ≤ initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d beta
        (3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4))
    (hstepMargin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W (etaKick n r expansion)
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) *
          fullEntryPostEntryEnergyCap target n B A) ≤
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 10) ^ 2)
    (hstable : 2 * etaInfinity *
      initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature
        target n r B A W expansion
          (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) ≤ 1)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M strictTau z).2‖ ≤
        covarianceHighRadius)
    (hentryAbove : epsilon <
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0)
    {t : ℕ} (ht : t ≤
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z) :
    initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z t ≤
      Real.exp (-(etaInfinity * nmu / 2) * (t : ℝ)) *
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 := by
  let E := fullEntryPostEntryEnergyCap target n B A
  let rho := paperStoppedRadius E epsilon nmu
  have hzFull : z ∈ fullEntryEvent n r B A W H := hz.1.1.1.1
  have hentryUpper : initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      E := by
    dsimp only [E]
    exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
      target B A W H (etaKick n r expansion) etaInfinity hB hA hW hetaInfinity
        hetaInfinity_lt_kick z hzFull hfirstKick
  have henergy : 0 < E :=
    lt_of_lt_of_le (lt_trans hepsilon hentryAbove) hentryUpper
  have hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2 := by
    exact initializedMMNNPaperHorizon_budget_of_entry_le_and_paperStoppedRadius
      target (etaKick n r expansion) etaInfinity E nmu epsilon z hentryUpper
        hentryAbove henergy hepsilon hetaInfinity hnmu hbudgetStep
          (by simpa only [E] using hbudgetLog)
  have hrho : 0 ≤ rho := paperStoppedRadius_nonneg E epsilon nmu
  have hstepMargin' : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
          rho * E) ≤
        (rho / 10) ^ 2 := by
    apply fullEntryEvent_candidateMargin_of_postEntryTangentCap
      target B A W H (etaKick n r expansion) etaInfinity E rho hB hA hW hetaInfinity
        hetaInfinity_lt_kick z hzFull (by positivity) hrho
    simpa only [E, rho] using hstepMargin
  apply initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_exponential_bound
    target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
    delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta etaInfinity E rho
      nmu epsilon
    hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity hetaInfinity_lt_kick
    hrho hnmu hrate
  · simpa only [E, rho] using hinitialBudget
  · simpa only [E, rho] using htransport
  · exact hmargin
  · simpa only [E, rho] using hplScale
  · exact hz
  · exact hhighFull
  · exact hentryUpper
  · exact hbudget
  · exact hstepMargin'
  · intro s hs
    simpa only [initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature, E, rho]
      using
      (fullEntryManuscriptBudgetCurvatureSchedule
        (n := n) (r := r) target B A W (etaKick n r expansion) etaInfinity rho hB hA hetaInfinity
          hetaInfinity_lt_kick hrho hstable) s
  · exact hentryAbove
  · exact ht

end RealTrigPolynomial

end

end MMNNTrain
