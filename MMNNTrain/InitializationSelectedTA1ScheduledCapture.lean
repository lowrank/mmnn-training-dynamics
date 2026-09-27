import MMNNTrain.InitializationPostKickScheduledSpatialCapture
import MMNNTrain.InitializationTA1SpatialEnvelopeCaptureBudget

/-!
# Initialized capture under the manuscript-selected TA1 schedule

This owner supplies the spatial delta, finite-horizon drift, and kernel-motion
budgets from the selected scalar schedule. The analytic events and deterministic
capture hypotheses remain explicit inputs.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set

noncomputable section

def selectedTA1CaptureLambda (zeta Ktgt Ksh deltaExp : ℝ) : ℝ :=
  selectedLambdaExponent zeta Ktgt Ksh deltaExp

def selectedTA1CaptureRankScale
    (zeta Keff Ktgt Ksh deltaExp : ℝ) : ℝ :=
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp
  selectedRankExponent (selectedAnchorExponent lambda) Q lambda zeta deltaExp

def selectedTA1CaptureMu
    (n : ℕ) (zeta Keff Ktgt Ksh deltaExp : ℝ) : ℝ :=
  (Real.log (n : ℝ)) ^
    (-(selectedQExponent zeta Keff deltaExp +
      selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp))

def selectedTA1CaptureEpsilon (n : ℕ) (zeta : ℝ) : ℝ :=
  logarithmicTailTolerance n zeta

def selectedTA1CaptureKick
    (n : ℕ) (zeta Keff Ktgt Ksh deltaExp : ℝ) : ℝ :=
  etaKick n
    (logarithmicHiddenRank
      (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n)
    ((Real.log (n : ℝ)) ^ selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp)

def selectedTA1CaptureDelta
    (n : ℕ) (E zeta Keff Ktgt Ksh deltaExp : ℝ) : ℝ :=
  let epsilon := selectedTA1CaptureEpsilon n zeta
  let mu := selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp
  min (mu / 8)
    (mu * Real.sqrt epsilon /
      (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon)))

def selectedTA1CaptureRadius
    (n : ℕ) (E zeta Keff Ktgt Ksh deltaExp : ℝ) : ℝ :=
  paperStoppedRadius E (selectedTA1CaptureEpsilon n zeta)
    ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp)

/-- Non-scalar inputs for the initialized capture theorem at the selected
rank, rate, loss threshold, and stopped radius. The record contains the
paper's event and analytic estimates, while the scalar budgets are supplied
by `eventually_selectedTA1KernelMotionEnvelope_captureBudgets` below. -/
structure SelectedTA1ScheduledCaptureData
    (target : RealTrigPolynomial) (n : ℕ)
    (zeta Keff Ktgt Ksh deltaExp Dfield : ℝ) (E : ℝ) where
  d : ℕ
  L : ℕ
  netN : ℕ
  B : ℝ
  A : ℝ
  W : ℝ
  H : ℝ
  coreRadius : ℝ
  step : ℝ
  epsilonNet : ℝ
  scoreRadius : ℝ
  residualFloor : ℝ
  sourceRadius : ℝ
  etaInfinity : ℝ
  hB : 0 ≤ B
  hA : 0 ≤ A
  hW : 0 ≤ W
  hH0 : 0 ≤ H
  hetaKick : 0 ≤ selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp
  hInfinity : 0 < etaInfinity
  hKick : etaInfinity < selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp
  hsmall : etaInfinity *
    ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) ≤ 1 / 4
  hBcap : B ≤ 2
  hAcap : A ≤ 2
  hWcap : W ≤ 2
  hHcap : H ≤ 2
  hn : 40 ≤ n
  hrank : (logarithmicHiddenRank
      (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n : ℝ) ≤
        2 * (n : ℝ)
  htargetCoeff : target.coefficientSum ≤ (n : ℝ)
  hetaKickCap : selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp ≤ 1
  sample : InitializationCoordinate n
    (logarithmicHiddenRank
      (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n) → ℝ
  hcore : sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n (logarithmicHiddenRank
      (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n)
    d L netN B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
  hTA1 : sample ∈ initializationPostKickTA1InputGoodEvent
    (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) Dfield target n
  hentry : initializedMMNNPostEntryLoss target
      (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp) etaInfinity sample 0 = E
  hrhoCap : selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp ≤ (n : ℝ)
  hstableLoss : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (scheduledTA1JacobianEnvelope target n
        (logarithmicHiddenRank
          (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n)
        Dfield (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
        (selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp))
      (scheduledTA1NetworkHessianEnvelope target n
        (logarithmicHiddenRank
          (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n)
        Dfield (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
        (selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp)) ≤ 1
  hstableJacobian : 2 * etaInfinity *
      (scheduledTA1JacobianEnvelope target n
        (logarithmicHiddenRank
          (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n)
        Dfield (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
        (selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp)) ^ 2 ≤ 1
  hmargin : 4 * etaInfinity * Real.sqrt E *
      scheduledTA1JacobianEnvelope target n
        (logarithmicHiddenRank
          (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n)
        Dfield (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
        (selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp) ≤
      selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp / 10
  chi : ℝ → ℝ
  hcut : TeXSmoothSpectralCutoff chi
  hentryFilter : ‖normalizedTangentSmoothSpectralLowFilter
      (decodeInitialization sample).1
      ((initializedPopulationGradientRun target
        (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp) etaInfinity
          sample).postEntryTrajectory 0)
      chi (selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp)
      (residualL2 (decodeInitialization sample).1
        ((initializedPopulationGradientRun target
          (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp) etaInfinity
            sample).postEntryTrajectory 0)
        target.continuous_eval)‖ ≤
      Real.sqrt (selectedTA1CaptureEpsilon n zeta) / 16
  hTaylorBudget : 2 * scheduledTA1NetworkHessianEnvelope target n
      (logarithmicHiddenRank
        (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n)
      Dfield (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
      (selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp) *
      etaInfinity * E ≤ Real.sqrt (selectedTA1CaptureEpsilon n zeta) / 32

/-- For all sufficiently large widths, the manuscript-selected TA1 schedule
closes initialized capture from the analytic and event inputs in
`SelectedTA1ScheduledCaptureData`. The schedule supplies `delta ≤ mu/8`, the
finite-horizon drift budget, and the kernel-motion fit; no unconditional
capture or probability estimate is asserted here. -/
theorem eventually_initializedPostEntry_captureBy_paperHorizon_of_selectedTA1Schedule
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ E, selectedTA1CaptureEpsilon n zeta < E → E ≤ energyCap →
        ∀ data : SelectedTA1ScheduledCaptureData target n zeta Keff Ktgt Ksh
          deltaExp Dfield E,
          HitsBy
            (initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              data.etaInfinity data.sample)
            (selectedTA1CaptureEpsilon n zeta)
            (paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (data.etaInfinity * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2)) := by
  have hbudgets := eventually_selectedTA1KernelMotionEnvelope_captureBudgets
    target hzeta hKeff hKtgt hKsh hdeltaExp hDfield henergyCap htarget
  filter_upwards [hbudgets] with n hbudgets
  intro E hE hEcap data
  let rankScale := selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp
  let epsilon := selectedTA1CaptureEpsilon n zeta
  let mu := selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp
  let etaKickValue := selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp
  let rho := selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp
  let delta := selectedTA1CaptureDelta n E zeta Keff Ktgt Ksh deltaExp
  let J := scheduledTA1JacobianEnvelope target n
    (logarithmicHiddenRank rankScale n) Dfield etaKickValue rho
  let Hf := scheduledTA1NetworkHessianEnvelope target n
    (logarithmicHiddenRank rankScale n) Dfield etaKickValue rho
  let HL := populationLossDirectionalRegularityBound E J Hf
  have hnlarge : 1 < n := by
    have hn40 := data.hn
    omega
  have hell : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hnlarge)
  have hmu : 0 < mu := by
    dsimp [mu, selectedTA1CaptureMu]
    exact Real.rpow_pos_of_pos hell _
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon, selectedTA1CaptureEpsilon]
    exact logarithmicTailTolerance_pos hnlarge zeta
  have hselectedBudgets := hbudgets E
    (by simpa [epsilon, selectedTA1CaptureEpsilon] using hE)
    hEcap data.etaInfinity data.hInfinity (by
      simpa [mu, selectedTA1CaptureMu, selectedTA1CaptureLambda,
        selectedTA1CaptureEpsilon] using data.hsmall)
  rcases hselectedBudgets with
    ⟨_hdeltaNonneg, hdeltaCap, _hdeltaTolerance, hdriftBudget, hmoveBudget⟩
  have hdelta : delta ≤ mu / 8 := by
    simpa [delta, mu, epsilon, selectedTA1CaptureDelta,
      selectedTA1CaptureMu, selectedTA1CaptureLambda,
      selectedTA1CaptureEpsilon] using hdeltaCap
  have hmoveBudget' : scheduledTA1KernelMotionEnvelope target n
      (logarithmicHiddenRank rankScale n) Dfield etaKickValue rho ≤ delta := by
    simpa [delta, rankScale, epsilon, mu, rho, etaKickValue,
      selectedTA1CaptureDelta, selectedTA1CaptureRankScale,
      selectedTA1CaptureEpsilon, selectedTA1CaptureMu, selectedTA1CaptureRadius,
      selectedTA1CaptureKick, selectedTA1CaptureLambda] using hmoveBudget
  have hdriftBudget' :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E epsilon (data.etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          data.etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt epsilon / 32 := by
    simpa [delta, epsilon, mu, selectedTA1CaptureDelta,
      selectedTA1CaptureEpsilon, selectedTA1CaptureMu,
      selectedTA1CaptureLambda] using hdriftBudget
  have hentry :
      initializedMMNNPostEntryLoss target etaKickValue data.etaInfinity data.sample 0 = E := by
    simpa [etaKickValue, selectedTA1CaptureKick, selectedTA1CaptureLambda] using data.hentry
  let run := initializedPopulationGradientRun target etaKickValue data.etaInfinity data.sample
  have hentryRun : run.postEntryLossTrace 0 = E := by
    simpa only [run, initializedMMNNPostEntryLoss] using hentry
  have hrunEtaInfinity : run.etaInfinity = data.etaInfinity := by
    rfl
  have hJdef : J = scheduledTA1JacobianEnvelope target n
      (logarithmicHiddenRank rankScale n) Dfield etaKickValue rho := rfl
  have hHfdef : Hf = scheduledTA1NetworkHessianEnvelope target n
      (logarithmicHiddenRank rankScale n) Dfield etaKickValue rho := rfl
  have hHLdef : HL = populationLossDirectionalRegularityBound E J Hf := rfl
  have hresult := initializedPostEntry_captureBy_paperHorizon_of_scheduledTA1SpatialEvent
    target rankScale Dfield
    data.B data.A data.W data.H data.coreRadius data.step data.epsilonNet
    data.scoreRadius data.residualFloor data.sourceRadius etaKickValue
    data.etaInfinity mu epsilon E delta J HL Hf
    data.hB data.hA data.hW data.hH0 data.hetaKick hmu hepsilon hE
    data.hInfinity data.hKick data.hsmall data.hBcap data.hAcap data.hWcap data.hHcap
    data.hn data.hrank data.htargetCoeff data.hetaKickCap data.sample data.hcore data.hTA1
    hentryRun data.hrhoCap hJdef hHfdef hHLdef data.hstableLoss data.hstableJacobian hdelta
    data.hmargin data.chi data.hcut data.hentryFilter hdriftBudget' data.hTaylorBudget
    hmoveBudget'
  have hresult' : HitsBy run.postEntryLossTrace epsilon
      (paperHorizon E epsilon (data.etaInfinity * ((n : ℝ) * mu) / 2)) := by
    change HitsBy run.postEntryLossTrace epsilon
      (paperHorizon (run.postEntryLossTrace 0) epsilon
        (run.etaInfinity * ((n : ℝ) * mu) / 2)) at hresult
    rw [hentryRun, hrunEtaInfinity] at hresult
    exact hresult
  simpa [run, initializedMMNNPostEntryLoss, epsilon, mu, etaKickValue,
    selectedTA1CaptureEpsilon, selectedTA1CaptureMu,
    selectedTA1CaptureKick, selectedTA1CaptureLambda] using hresult'

end

end MMNNTrain
