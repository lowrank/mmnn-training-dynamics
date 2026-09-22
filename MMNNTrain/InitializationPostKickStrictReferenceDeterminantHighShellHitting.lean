import MMNNTrain.InitializationFullEntryManuscriptBudgetPrefix
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellTail
import MMNNTrain.InitializedStoppedRegionCertificate
import MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShell

/-!
Finite paper-horizon closure of the strict-reference/direct-Taylor route.

Candidate containment is obtained from the existing stopped-prefix induction;
the new ballwise PL theorem supplies its local PL field on that finite ball.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The four-charge high-shell event yields the actual paper-horizon hitting
conclusion once the common finite stopped-prefix scalar budget is available. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_captureBy_paperHorizon
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity E rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hrho : 0 ≤ rho) (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon)
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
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
    (hmargin : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hpl_scale : nmu ≤ initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
      target n r B W fullRadius complementRadius expansion d beta (3 * rho / 4))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius)
    (hentry_upper : initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E)
    (hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hstep_margin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0) rho * E) ≤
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
    hetaInfinity hetaInfinity_lt_kick hnmu hrate hepsilon hentry_upper
  · linarith
  · exact hbudget
  · right
    let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
    have hzero_ball : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory 0) ≤ 3 * rho / 4 := by
      simp [trainableEuclideanDistance]
      linarith
    have hzero := initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_ball_pl
      target hn B A W H strictTau expansion fullRadius complementRadius hd
      delta sourceTau highRadius amplitudeRadius residualFloor alpha beta (3 * rho / 4) etaInfinity
      hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      (hetaInfinity.le.trans hetaInfinity_lt_kick.le) (by linarith)
      hinitial_budget htransport hmargin hz hhighFull (run.postEntryTrajectory 0)
      (by simpa only [run] using hzero_ball)
    have hloss_nonneg : 0 ≤ initializedMMNNPostEntryLoss
        target (etaKick n r expansion) etaInfinity z 0 :=
      initializedMMNNPostEntryLoss_nonneg target (etaKick n r expansion) etaInfinity z 0
    have hscale := mul_le_mul_of_nonneg_right hpl_scale hloss_nonneg
    have hzero' : initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta (3 * rho / 4) *
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
      simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant,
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
      hentry_upper hrho hbudget hstep_margin hstable t ht
  · intro t _ hdistance _
    let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
    have hball : trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory (t + 1)) ≤ 3 * rho / 4 := by
      simpa only [run, initializedMMNNPostEntryDistance] using hdistance
    have hpl := initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_ball_pl
      target hn B A W H strictTau expansion fullRadius complementRadius hd
      delta sourceTau highRadius amplitudeRadius residualFloor alpha beta (3 * rho / 4) etaInfinity
      hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one
      (hetaInfinity.le.trans hetaInfinity_lt_kick.le) (by linarith)
      hinitial_budget htransport hmargin hz hhighFull (run.postEntryTrajectory (t + 1))
      (by simpa only [run] using hball)
    have hloss_nonneg : 0 ≤ initializedMMNNPostEntryLoss
        target (etaKick n r expansion) etaInfinity z (t + 1) :=
      initializedMMNNPostEntryLoss_nonneg target (etaKick n r expansion) etaInfinity z (t + 1)
    have hscale := mul_le_mul_of_nonneg_right hpl_scale hloss_nonneg
    have hpl' : initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta (3 * rho / 4) *
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z
          (t + 1) := by
      simpa only [initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant,
        initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq, run,
        initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
        ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
        populationLossTrace, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        learningRate_zero, populationGradientTrajectory] using hpl
    exact hscale.trans hpl'

/-/ A single twice-infinity stability inequality implies the per-time
stability hypotheses required by the finite stopped-prefix capture theorem.
This is only an interface compression: all analytic, entry, and transport
premises of the preceding theorem remain explicit. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_captureBy_paperHorizon_of_scalarStability
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity E rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hrho : 0 ≤ rho) (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hepsilon : 0 < epsilon)
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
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
    (hmargin : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hpl_scale : nmu ≤ initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
      target n r B W fullRadius complementRadius expansion d beta (3 * rho / 4))
    (hcurvature : 0 ≤ populationLossLineUniformCurvatureQuadraticConstant n
      (B + (etaKick n r expansion *
        Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
        (n : ℝ) *
          (A + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
        target.coefficientSum)
      (A + (etaKick n r expansion *
        Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
      ((r : ℝ) * W ^ 2))
    (hstable_twice : 2 * etaInfinity *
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
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
        fullRadius + complementRadius)
    (hentry_upper : initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E)
    (hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hstep_margin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0) rho * E) ≤
        (rho / 10) ^ 2) :
    HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z) := by
  apply initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_captureBy_paperHorizon
    (target := target) (hn := hn) (B := B) (A := A) (W := W) (H := H)
    (strictTau := strictTau) (expansion := expansion) (fullRadius := fullRadius)
    (complementRadius := complementRadius) (hd := hd) (delta := delta)
    (sourceTau := sourceTau) (highRadius := highRadius)
    (amplitudeRadius := amplitudeRadius) (residualFloor := residualFloor)
    (alpha := alpha) (beta := beta) (etaInfinity := etaInfinity) (E := E)
    (rho := rho) (nmu := nmu) (epsilon := epsilon) (hB := hB) (hA := hA)
    (hW := hW) (hH := hH) (hdelta := hdelta) (hsourceTau := hsourceTau)
    (halpha := halpha) (hbeta := hbeta) (hbeta_lt_one := hbeta_lt_one)
    (hetaInfinity := hetaInfinity) (hetaInfinity_lt_kick := hetaInfinity_lt_kick)
    (hrho := hrho) (hnmu := hnmu) (hrate := hrate) (hepsilon := hepsilon)
    (hinitial_budget := hinitial_budget) (htransport := htransport)
    (hmargin := hmargin) (hpl_scale := hpl_scale) (z := z) (hz := hz)
    (hhighFull := hhighFull) (hentry_upper := hentry_upper) (hbudget := hbudget)
    (hstep_margin := hstep_margin) (hstable := by
      intro t ht
      exact learningRate_mul_le_one_of_twiceInfinity_mul_le_one
        (by omega) hetaInfinity hetaInfinity_lt_kick hcurvature hstable_twice)

/-- The finite stopped-prefix induction also supplies literal candidate-ball
containment on the synchronized high-shell event.  This is the finite
version needed by the paper-horizon certificate; it does not assert
containment after the selected horizon. -/
theorem initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_candidateSegment_distance_le_of_manuscriptBudget
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ}
    (delta sourceTau highRadius amplitudeRadius residualFloor : ℝ)
    (etaInfinity E rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity)
    (hKick : etaInfinity < etaKick n r expansion)
    (hrho : 0 ≤ rho)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (N : ℕ)
    (hentry_upper :
      initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ E)
    (hbudget : 4 * E * etaInfinity * N ≤ (3 * rho / 4) ^ 2)
    (hstep_margin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
        rho * E) ≤ (rho / 10) ^ 2)
    (hstable : ∀ t < N, learningRate (etaKick n r expansion) etaInfinity (t + 1) *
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
    ∀ t < N, ∀ s ∈ Set.Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryCandidateSegment t s) ≤ rho := by
  exact fullEntryEvent_initializedPopulationGradientRun_postEntry_candidateSegment_distance_le_of_manuscriptBudget
    target B A W H (etaKick n r expansion) etaInfinity E rho hB hA hW hInfinity hKick z
    hz.1.1.1.1.1 N hentry_upper hrho hbudget hstep_margin hstable

end RealTrigPolynomial

end

end MMNNTrain
