import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickScheduledSpatialCapture
import MMNNTrain.Initialization.Trajectory.InitializationTA1SpatialEnvelopeCaptureBudget
import MMNNTrain.Initialization.Trajectory.InitializationSelectedTA1RegularityEnvelopeBounds
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickSharedQuantileDynamicsScalars
import MMNNTrain.Initialization.Trajectory.InitializationSelectedStoppedRateControls
import MMNNTrain.Initialization.Trajectory.InitializationSelectedPaperHorizonBudget
import MMNNTrain.Initialization.Trajectory.InitializationPaperStoppedRadiusBudget

/-!
## Mathematical correspondence

Role: Selected-schedule capture assembly.
Mathematical content: Selected scalar margins assemble scheduled net and amplitude events with
actual entry control into least-hit geometric capture.
Lean entry: `eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry`.
Manuscript references (secondary): `lem: final scalar check`, `thm: scalar capture`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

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

def selectedTA1CaptureKanc (zeta Ktgt Ksh deltaExp : ℝ) : ℝ :=
  selectedAnchorExponent (selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp)

def selectedTA1CaptureEtaInfinity
    (n : ℕ) (zeta Ktgt Ksh deltaExp : ℝ) : ℝ :=
  etaInfinity n (selectedStepExponent
    (selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp) deltaExp)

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

/-- The selected stopped radius is eventually below the width whenever the
entry energy is below a fixed cap. This supplies the deterministic radius
field of the selected-capture record from its energy bound. -/
theorem eventually_selectedTA1CaptureRadius_le_width
    {zeta Keff Ktgt Ksh deltaExp energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in atTop,
      ∀ E, selectedTA1CaptureEpsilon n zeta < E → E ≤ energyCap →
        selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp ≤ (n : ℝ) := by
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
  let p := Q + lambda + 1
  let C := |Real.log (2 * energyCap)| + zeta + 1
  have hQ : 0 < Q := by
    dsimp [Q]
    exact selectedQExponent_pos hzeta.le hKeff hdeltaExp
  have hlam : 0 < lambda := by
    dsimp [lambda]
    exact selectedLambdaExponent_pos hzeta.le hKtgt hKsh hdeltaExp
  have hp : 0 < p := by dsimp [p]; linarith
  have hlogSmall :=
    ((isLittleO_log_rpow_rpow_atTop p (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left 2
  have hlogPower : ∀ᶠ n : ℕ in atTop,
      2 * (Real.log (n : ℝ)) ^ p ≤ (n : ℝ) := by
    filter_upwards [hlogSmall.eventuallyLE, eventually_ge_atTop 2] with n hsmall hn
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp0 : 0 ≤ (Real.log (n : ℝ)) ^ p :=
      Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) _
    have hnorm : |2 * (Real.log (n : ℝ)) ^ p| ≤ |(n : ℝ)| := by
      simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_one] using hsmall
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hp0), abs_of_nonneg hn0] at hnorm
    exact hnorm
  have hconstant : 0 < 16 * energyCap * C := by
    dsimp [C]
    positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hwidthSq : ∀ᶠ n : ℕ in atTop,
      16 * energyCap * C ≤ (n : ℝ) ^ 2 := by
    have hlarge : ∀ᶠ n : ℕ in atTop,
        max 1 (16 * energyCap * C) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (max 1 (16 * energyCap * C)))
    filter_upwards [hlarge] with n hn
    have hn1 : 1 ≤ (n : ℝ) := le_trans (le_max_left _ _) hn
    have hnc : 16 * energyCap * C ≤ (n : ℝ) := le_trans (le_max_right _ _) hn
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    exact hnc.trans hnsq
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogLower : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    hlogAtTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlogPower, hwidthSq, hlogLower, eventually_ge_atTop 2] with
    n hlogPower hwidthSq hlogLower hn
  intro E hE hEcap
  let ell := Real.log (n : ℝ)
  let epsilon := selectedTA1CaptureEpsilon n zeta
  let mu := selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp
  let rho := selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hell : 0 < ell := by
    dsimp [ell]
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hellOne : 1 ≤ ell := by simpa only [ell] using hlogLower
  have hEpsilon : epsilon = ell ^ (-zeta) := by
    simp [epsilon, selectedTA1CaptureEpsilon, logarithmicTailTolerance, ell]
  have hepsilon : 0 < epsilon := by
    exact logarithmicTailTolerance_pos (by omega) zeta
  have hEpos : 0 < E := lt_trans hepsilon hE
  have hmuEq : mu = ell ^ (-(Q + lambda)) := by
    simp [mu, selectedTA1CaptureMu, selectedQExponent, Q, lambda,
      selectedTA1CaptureLambda, selectedLambdaExponent, ell]
  have hmu : 0 < mu := by
    rw [hmuEq]
    exact Real.rpow_pos_of_pos hell _
  have hratio : 1 < 2 * E / epsilon := by
    apply (lt_div_iff₀ hepsilon).2
    nlinarith
  have hlogRatio : 0 < Real.log (2 * E / epsilon) := Real.log_pos hratio
  have hlogellNonneg : 0 ≤ Real.log ell := Real.log_nonneg hellOne
  have hratioEq : 2 * E / epsilon = 2 * E * ell ^ zeta := by
    rw [hEpsilon, div_eq_mul_inv, Real.rpow_neg hell.le]
    simp
  have hratioBound : 2 * E * ell ^ zeta ≤ 2 * energyCap * ell ^ zeta := by
    gcongr
  have hlogRatioBound : Real.log (2 * E / epsilon) ≤ C * ell := by
    calc
      Real.log (2 * E / epsilon) = Real.log (2 * E * ell ^ zeta) := by rw [hratioEq]
      _ ≤ Real.log (2 * energyCap * ell ^ zeta) :=
        Real.log_le_log (by positivity) hratioBound
      _ = Real.log (2 * energyCap) + zeta * Real.log ell := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hell]
      _ ≤ |Real.log (2 * energyCap)| + zeta * ell := by
        exact add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left
          (Real.log_le_self hell.le) hzeta.le)
      _ ≤ C * ell := by
        dsimp [C]
        have hcoef : 0 ≤ |Real.log (2 * energyCap)| + zeta := by positivity
        nlinarith [mul_nonneg (abs_nonneg (Real.log (2 * energyCap)))
          (sub_nonneg.mpr hellOne)]
  have hnmu : 0 < (n : ℝ) * mu := mul_pos hnreal hmu
  have hlogNonneg : 0 ≤ Real.log (2 * E / epsilon) := hlogRatio.le
  have hrhoSq : rho ^ 2 =
      32 * E / ((n : ℝ) * mu) * Real.log (2 * E / epsilon) := by
    simpa [rho, selectedTA1CaptureRadius, epsilon, mu,
      selectedTA1CaptureEpsilon, selectedTA1CaptureMu] using
      paperStoppedRadius_sq hEpos.le hnmu hlogNonneg
  have hmuInverse : mu⁻¹ = ell ^ (Q + lambda) := by
    rw [hmuEq, Real.rpow_neg hell.le]
    simp
  have hpower : ell ^ (Q + lambda) * ell = ell ^ p := by
    calc
      ell ^ (Q + lambda) * ell = ell ^ (Q + lambda) * ell ^ (1 : ℝ) := by simp
      _ = ell ^ ((Q + lambda) + 1) := by rw [← Real.rpow_add hell]
      _ = ell ^ p := by rfl
  have hrhoFormula : rho ^ 2 =
      32 * E * ell ^ (Q + lambda) * Real.log (2 * E / epsilon) / (n : ℝ) := by
    calc
      rho ^ 2 = 32 * E / ((n : ℝ) * mu) * Real.log (2 * E / epsilon) := hrhoSq
      _ = 32 * E * mu⁻¹ * Real.log (2 * E / epsilon) / (n : ℝ) := by
        field_simp [hnreal.ne', hmu.ne']
      _ = 32 * E * ell ^ (Q + lambda) * Real.log (2 * E / epsilon) / (n : ℝ) := by
        rw [hmuInverse]
  have hproduct : E * Real.log (2 * E / epsilon) ≤ energyCap * (C * ell) :=
    mul_le_mul hEcap hlogRatioBound hlogNonneg henergyCap.le
  have hfactor : 0 ≤ 32 * ell ^ (Q + lambda) / (n : ℝ) := by positivity
  have hrhoBound : rho ^ 2 ≤ 32 * energyCap * C * ell ^ p / (n : ℝ) := by
    rw [hrhoFormula]
    calc
      32 * E * ell ^ (Q + lambda) * Real.log (2 * E / epsilon) / (n : ℝ) =
          (32 * ell ^ (Q + lambda) / (n : ℝ)) *
            (E * Real.log (2 * E / epsilon)) := by ring
      _ ≤ (32 * ell ^ (Q + lambda) / (n : ℝ)) * (energyCap * (C * ell)) :=
        mul_le_mul_of_nonneg_left hproduct hfactor
      _ = 32 * energyCap * C * (ell ^ (Q + lambda) * ell) / (n : ℝ) := by ring
      _ = 32 * energyCap * C * ell ^ p / (n : ℝ) := by rw [hpower]
  have hlogPower' : ell ^ p ≤ (n : ℝ) / 2 := by
    dsimp [ell]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [hlogPower]
  have hrhoFinal : rho ^ 2 ≤ 16 * energyCap * C := by
    calc
      rho ^ 2 ≤ 32 * energyCap * C * ell ^ p / (n : ℝ) := hrhoBound
      _ ≤ 32 * energyCap * C * ((n : ℝ) / 2) / (n : ℝ) := by
        gcongr
      _ = 16 * energyCap * C := by field_simp [hnreal.ne']; ring
  have hrhoSq : rho ^ 2 ≤ (n : ℝ) ^ 2 := hrhoFinal.trans hwidthSq
  have hrhoNonneg : 0 ≤ rho := by
    exact paperStoppedRadius_nonneg E epsilon ((n : ℝ) * mu)
  exact (sq_le_sq₀ hrhoNonneg hnreal.le).mp hrhoSq

/-- Non-scalar inputs for the initialized capture theorem at the selected
rank, rate, loss threshold, and stopped radius. The late-step rate is fixed to
the selected exponent schedule; regularity and one-step scalar budgets are
derived by the eventual capture theorem below. -/
structure SelectedTA1FixedRateScheduledCaptureData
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
  hB : 0 ≤ B
  hA : 0 ≤ A
  hW : 0 ≤ W
  hH0 : 0 ≤ H
  hetaKick : 0 ≤ selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp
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
      (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
      (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) sample 0 = E
  hrhoCap : selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp ≤ (n : ℝ)
  chi : ℝ → ℝ
  hcut : TeXSmoothSpectralCutoff chi
  hentryFilter : ‖normalizedTangentSmoothSpectralLowFilter
      (decodeInitialization sample).1
      ((initializedPopulationGradientRun target
        (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
        (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp)
          sample).postEntryTrajectory 0)
      chi (selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp)
      (residualL2 (decodeInitialization sample).1
        ((initializedPopulationGradientRun target
          (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
          (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp)
            sample).postEntryTrajectory 0)
        target.continuous_eval)‖ ≤
      Real.sqrt (selectedTA1CaptureEpsilon n zeta) / 16

/-- Net-only inputs for the selected stopped-capture proof. -/
structure SelectedTA1ScheduledNetCaptureData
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
  hB : 0 ≤ B
  hA : 0 ≤ A
  hW : 0 ≤ W
  hH0 : 0 ≤ H
  hetaKick : 0 ≤ selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp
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
  hnet : sample ∈ initializationPostKickAnalyticCurveNetGoodEvent
    n (logarithmicHiddenRank
      (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n)
    d L netN B A W H coreRadius step epsilonNet
  hTA1 : sample ∈ initializationPostKickTA1InputGoodEvent
    (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) Dfield target n
  hentry : initializedMMNNPostEntryLoss target
      (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
      (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) sample 0 = E
  hrhoCap : selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp ≤ (n : ℝ)
  chi : ℝ → ℝ
  hcut : TeXSmoothSpectralCutoff chi
  hentryFilter : ‖normalizedTangentSmoothSpectralLowFilter
      (decodeInitialization sample).1
      ((initializedPopulationGradientRun target
        (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
        (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp)
          sample).postEntryTrajectory 0)
      chi (selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp)
      (residualL2 (decodeInitialization sample).1
        ((initializedPopulationGradientRun target
          (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
          (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp)
            sample).postEntryTrajectory 0)
        target.continuous_eval)‖ ≤
      Real.sqrt (selectedTA1CaptureEpsilon n zeta) / 16

/-- Forget the strict source-alignment component of the original capture data. -/
def SelectedTA1FixedRateScheduledCaptureData.toNetData
    {target : RealTrigPolynomial} {n : ℕ}
    {zeta Keff Ktgt Ksh deltaExp Dfield E : ℝ}
    (data : SelectedTA1FixedRateScheduledCaptureData target n zeta Keff Ktgt Ksh deltaExp Dfield E) :
    SelectedTA1ScheduledNetCaptureData target n zeta Keff Ktgt Ksh deltaExp Dfield E :=
  {
    d := data.d
    L := data.L
    netN := data.netN
    B := data.B
    A := data.A
    W := data.W
    H := data.H
    coreRadius := data.coreRadius
    step := data.step
    epsilonNet := data.epsilonNet
    scoreRadius := data.scoreRadius
    hB := data.hB
    hA := data.hA
    hW := data.hW
    hH0 := data.hH0
    hetaKick := data.hetaKick
    hBcap := data.hBcap
    hAcap := data.hAcap
    hWcap := data.hWcap
    hHcap := data.hHcap
    hn := data.hn
    hrank := data.hrank
    htargetCoeff := data.htargetCoeff
    hetaKickCap := data.hetaKickCap
    sample := data.sample
    hnet := data.hcore.1.1
    hTA1 := data.hTA1
    hentry := data.hentry
    hrhoCap := data.hrhoCap
    chi := data.chi
    hcut := data.hcut
    hentryFilter := data.hentryFilter }


/-- The selected capture schedule's rate compatibility and scalar inputs for
finite-prefix half-descent, stated using the same Jacobian and Hessian
envelopes as the deterministic prefix lemma. -/
def selectedTA1ScheduledPrefixScalarMargins
    (target : RealTrigPolynomial) (n : ℕ)
    (zeta Keff Ktgt Ksh deltaExp Dfield E : ℝ) : Prop :=
  let r := logarithmicHiddenRank
    (selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp) n
  let eta := selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp
  let rho := selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp
  let J := scheduledTA1JacobianEnvelope target n r Dfield
    (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp) rho
  let Hf := scheduledTA1NetworkHessianEnvelope target n r Dfield
    (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp) rho
  (0 < eta ∧ eta < selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp) ∧
    (4 * eta ^ 2 * (2 * J ^ 2 * E) ≤ (rho / 10) ^ 2 ∧
      2 * eta * populationLossDirectionalRegularityBound E J Hf ≤ 1)

set_option maxHeartbeats 4000000 in
/-- The selected scalar schedule also exports least-first-hit geometric decay,
sharing the existing capture proof and all derived one-step budgets. -/
theorem eventually_initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_selectedTA1NetSchedule
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ E, selectedTA1CaptureEpsilon n zeta < E → E ≤ energyCap →
        ∀ data : SelectedTA1ScheduledNetCaptureData target n zeta Keff Ktgt Ksh
          deltaExp Dfield E,
          ((∀ m ≤ paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2),
            initializedMMNNPostEntryLoss target
                (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m ≤
                selectedTA1CaptureEpsilon n zeta ∨
              (n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp *
                initializedMMNNPostEntryLoss target
                  (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                  (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m ≤
                initializedMMNNPostEntryGradientSq target
                  (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                  (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m) ∧
          (HitsBy
            (initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample)
            (selectedTA1CaptureEpsilon n zeta)
            (paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2)) ∧
          selectedTA1ScheduledPrefixScalarMargins target n zeta Keff Ktgt Ksh
            deltaExp Dfield E)) ∧
          (∃ tau : ℕ,
            tau ≤ paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
                ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2) ∧
            initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample tau ≤
                selectedTA1CaptureEpsilon n zeta ∧
            (∀ t < tau, selectedTA1CaptureEpsilon n zeta <
              initializedMMNNPostEntryLoss target
                (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample t) ∧
            (∀ t ≤ tau, initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample t ≤
                Real.exp (-(selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
                  ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2) *
                    (t : ℝ)) * E)) := by
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp
  let Kanc := selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp
  let R := selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp
  let Mη := selectedStepExponent Kanc deltaExp
  let CJ := 1000 * (Dfield + 20)
  let CHf : ℝ := 8
  let CHL := 1000000 * (Dfield + 20) ^ 2 + 16 * Real.sqrt energyCap
  let Jcap : ℕ → ℝ := fun n ↦
    CJ * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ Kanc *
      Real.sqrt (Real.log (Real.log (n : ℝ)))
  let Hfcap : ℕ → ℝ := fun n ↦ CHf * (n : ℝ)
  let HLcap : ℕ → ℝ := fun n ↦
    CHL * (n : ℝ) * (Real.log (n : ℝ)) ^ (2 * Kanc) *
      Real.log (Real.log (n : ℝ))
  have hQ : 0 < Q := by
    dsimp [Q]
    exact selectedQExponent_pos hzeta.le hKeff hdeltaExp
  have hlam : 0 < lambda := by
    dsimp [lambda, selectedTA1CaptureLambda]
    exact selectedLambdaExponent_pos hzeta.le hKtgt hKsh hdeltaExp
  have hKancOne : 1 ≤ Kanc := by
    dsimp [Kanc, selectedTA1CaptureKanc, selectedTA1CaptureLambda]
    exact le_max_left _ _
  have hR : 2 ≤ R := by
    dsimp [R, selectedTA1CaptureRankScale, selectedTA1CaptureKanc,
      selectedTA1CaptureLambda, Q, lambda, Kanc]
    simp only [selectedRankExponent]
    have hQnonneg : 0 ≤ selectedQExponent zeta Keff deltaExp := hQ.le
    have hlamnonneg : 0 ≤ selectedLambdaExponent zeta Ktgt Ksh deltaExp := hlam.le
    have hKancOne' : 1 ≤ selectedAnchorExponent
        (selectedLambdaExponent zeta Ktgt Ksh deltaExp) := by
      simpa [Kanc, selectedTA1CaptureKanc, selectedTA1CaptureLambda,
        lambda] using hKancOne
    nlinarith [hzeta.le, hdeltaExp.le, hKancOne', hQnonneg, hlamnonneg]
  have hCJ : 0 < CJ := by dsimp [CJ]; positivity
  have hCHf : 0 < CHf := by norm_num [CHf]
  have hCHL : 0 < CHL := by dsimp [CHL]; positivity
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlogLower : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop (2 : ℝ))
  have hloglogLower : ∀ᶠ n : ℕ in atTop,
      1 ≤ Real.log (Real.log (n : ℝ)) :=
    hloglog.eventually (eventually_ge_atTop (1 : ℝ))
  have hrankLower : ∀ᶠ n : ℕ in atTop,
      1 ≤ (logarithmicHiddenRank R n : ℝ) := by
    filter_upwards [hlogLower] with n hell
    have hpow : 1 ≤ (Real.log (n : ℝ)) ^ R :=
      Real.one_le_rpow (by linarith) (by linarith [hR])
    have hceil : (Real.log (n : ℝ)) ^ R ≤
        (logarithmicHiddenRank R n : ℝ) := by
      dsimp [logarithmicHiddenRank]
      exact Nat.le_ceil _
    exact hpow.trans hceil
  have hJcaps : ∀ᶠ n : ℕ in atTop,
      let Kanc := selectedAnchorExponent
        (selectedLambdaExponent zeta Ktgt Ksh deltaExp)
      let ell := Real.log (n : ℝ)
      let h := Real.log ell
      0 ≤ Jcap n ∧
        Jcap n ≤ CJ * Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h := by
    filter_upwards [hlogLower, hloglogLower] with n hell hh
    dsimp only [Jcap]
    exact ⟨by positivity, le_rfl⟩
  have hHfcaps : ∀ᶠ n : ℕ in atTop,
      0 ≤ Hfcap n ∧ Hfcap n ≤ CHf * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℕ)] with n hn
    dsimp only [Hfcap]
    exact ⟨by positivity, le_rfl⟩
  have hHLcaps : ∀ᶠ n : ℕ in atTop,
      let Kanc := selectedAnchorExponent
        (selectedLambdaExponent zeta Ktgt Ksh deltaExp)
      let ell := Real.log (n : ℝ)
      let h := Real.log ell
      0 ≤ HLcap n ∧
        HLcap n ≤ CHL * (n : ℝ) * ell ^ (2 * Kanc) * h := by
    filter_upwards [hlogLower, hloglogLower] with n hell hh
    dsimp only [HLcap]
    exact ⟨by positivity, le_rfl⟩
  have hscalarTests := eventually_selected_postEntry_final_scalar_step_tests_of_envelopes
    (zeta := zeta) (Keff := Keff) (Ktgt := Ktgt) (Ksh := Ksh)
    (deltaExp := deltaExp) (energyCap := energyCap)
    (CJ := CJ) (CHf := CHf) (CHL := CHL)
    hzeta hKeff hKtgt hKsh hdeltaExp henergyCap hCJ hCHf hCHL
    Jcap Hfcap HLcap hJcaps hHfcaps hHLcaps
  have hrateControls := eventually_selected_stopped_rate_controls
    (r := 1) (1 : ℝ) Kanc Q lambda deltaExp
    (by norm_num) (by norm_num) (by linarith [hKancOne]) hQ hlam hdeltaExp
  have hregularities := eventually_selectedTA1_regularities_of_field_caps
    target hzeta hKeff hKtgt hKsh hdeltaExp hDfield henergyCap htarget
  have hbudgets := eventually_selectedTA1KernelMotionEnvelope_captureBudgets
    target hzeta hKeff hKtgt hKsh hdeltaExp hDfield henergyCap htarget
  filter_upwards [hbudgets, hregularities, hscalarTests, hrateControls, hrankLower,
    hlogLower, hloglogLower] with n hbudgets hregularities hscalarTests hrateControls
      hrankLower hell hloglogLarge
  intro E hE hEcap data
  let rankScale := selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp
  let epsilon := selectedTA1CaptureEpsilon n zeta
  let mu := selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp
  let etaInfinityValue := selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp
  let etaKickValue := selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp
  let rho := selectedTA1CaptureRadius n E zeta Keff Ktgt Ksh deltaExp
  let delta := selectedTA1CaptureDelta n E zeta Keff Ktgt Ksh deltaExp
  let ell := Real.log (n : ℝ)
  let r := logarithmicHiddenRank rankScale n
  have hrateParts := hrateControls
  rcases hrateParts with ⟨hnrate, hInfinityPositiveBase, hKickBase,
    _hnmuPositive, _hInfinityHalfSmall, hInfinitySmall⟩
  have hInfinity : 0 < etaInfinityValue := by
    simpa [etaInfinityValue, selectedTA1CaptureEtaInfinity, Kanc,
      selectedTA1CaptureKanc, selectedTA1CaptureLambda] using hInfinityPositiveBase
  have hsmall : etaInfinityValue * ((n : ℝ) * mu) ≤ 1 / 4 := by
    change etaInfinityValue *
      ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) ≤ 1 / 4
    rw [show -(Q + lambda) = -lambda + -Q by ring]
    simpa [etaInfinityValue, selectedTA1CaptureEtaInfinity, mu,
      selectedTA1CaptureMu, selectedTA1CaptureLambda, Kanc,
      selectedTA1CaptureKanc, Q, lambda] using hInfinitySmall
  have hhell : 1 ≤ ell := by
    dsimp [ell]
    linarith
  have hpowLambdaOne : 1 ≤ ell ^ lambda :=
    Real.one_le_rpow hhell hlam.le
  have hrankAtN : 1 ≤ (r : ℝ) := by
    change 1 ≤ (logarithmicHiddenRank R n : ℝ)
    exact hrankLower
  have hrankRootOne : 1 ≤ Real.sqrt (r : ℝ) :=
    Real.one_le_sqrt.mpr hrankAtN
  have hnRealPos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hKickNumerator : 1 ≤ Real.sqrt (r : ℝ) * ell ^ lambda := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ Real.sqrt (r : ℝ) * ell ^ lambda :=
        mul_le_mul hrankRootOne hpowLambdaOne (by norm_num) (by positivity)
  have hKickCompare : etaKick n 1 1 ≤ etaKick n r (ell ^ lambda) := by
    unfold etaKick
    apply (div_le_div_iff₀ hnRealPos hnRealPos).2
    have hnumeratorScaled :=
      mul_le_mul_of_nonneg_right hKickNumerator hnRealPos.le
    simpa [Real.sqrt_one, mul_comm, mul_left_comm, mul_assoc] using hnumeratorScaled
  have hKick : etaInfinityValue < etaKickValue := by
    exact lt_of_lt_of_le
      (by simpa [etaInfinityValue, selectedTA1CaptureEtaInfinity, Kanc,
        selectedTA1CaptureKanc, selectedTA1CaptureLambda] using hKickBase)
      (by simpa [etaKickValue, r, ell, rankScale,
        selectedTA1CaptureKick, selectedTA1CaptureRankScale,
        selectedTA1CaptureLambda, lambda] using hKickCompare)
  let J := scheduledTA1JacobianEnvelope target n
    r Dfield etaKickValue rho
  let Hf := scheduledTA1NetworkHessianEnvelope target n
    r Dfield etaKickValue rho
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
  have hEpos : 0 < E := lt_trans hepsilon hE
  have hselectedBudgets := hbudgets E
    (by simpa [epsilon, selectedTA1CaptureEpsilon] using hE)
    hEcap etaInfinityValue hInfinity (by
      simpa [mu, selectedTA1CaptureMu, selectedTA1CaptureLambda,
        selectedTA1CaptureEpsilon] using hsmall)
  rcases hselectedBudgets with
    ⟨_hdeltaNonneg, hdeltaCap, _hdeltaTolerance, hdriftBudget, hmoveBudget⟩
  have hdelta : delta ≤ mu / 8 := by
    simpa [delta, mu, epsilon, selectedTA1CaptureDelta,
      selectedTA1CaptureMu, selectedTA1CaptureLambda,
      selectedTA1CaptureEpsilon] using hdeltaCap
  have hmoveBudget' : scheduledTA1KernelMotionEnvelope target n
      r Dfield etaKickValue rho ≤ delta := by
    simpa [delta, rankScale, r, epsilon, mu, rho, etaKickValue,
      selectedTA1CaptureDelta, selectedTA1CaptureRankScale,
      selectedTA1CaptureEpsilon, selectedTA1CaptureMu, selectedTA1CaptureRadius,
      selectedTA1CaptureKick, selectedTA1CaptureLambda] using hmoveBudget
  have hdriftBudget' :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E epsilon (etaInfinityValue * ((n : ℝ) * mu) / 2) : ℝ) *
          etaInfinityValue * Real.sqrt (2 * E) ≤ Real.sqrt epsilon / 32 := by
    simpa [delta, epsilon, mu, selectedTA1CaptureDelta,
      selectedTA1CaptureEpsilon, selectedTA1CaptureMu,
      selectedTA1CaptureLambda] using hdriftBudget
  have hentry :
      initializedMMNNPostEntryLoss target etaKickValue etaInfinityValue data.sample 0 = E := by
    simpa [etaKickValue, selectedTA1CaptureKick, selectedTA1CaptureLambda] using data.hentry
  let run := initializedPopulationGradientRun target etaKickValue etaInfinityValue data.sample
  have hentryRun : run.postEntryLossTrace 0 = E := by
    simpa only [run, initializedMMNNPostEntryLoss] using hentry
  have hrunEtaInfinity : run.etaInfinity = etaInfinityValue := by
    rfl
  have hJdef : J = scheduledTA1JacobianEnvelope target n
      r Dfield etaKickValue rho := rfl
  have hHfdef : Hf = scheduledTA1NetworkHessianEnvelope target n
      r Dfield etaKickValue rho := rfl
  have hHLdef : HL = populationLossDirectionalRegularityBound E J Hf := rfl
  have hregularityBounds :
      0 ≤ J ∧ J ≤ Jcap n ∧
      0 ≤ Hf ∧ Hf ≤ Hfcap n ∧
      0 ≤ HL ∧ HL ≤ HLcap n := by
    exact hregularities E (le_of_lt hE) hEcap
  rcases hregularityBounds with
    ⟨hJnonneg, hJupper, hHfnonneg, hHfupper, hHLnonneg, hHLupper⟩
  have hscalarTestsAtE := hscalarTests E
    (by simpa [epsilon, selectedTA1CaptureEpsilon] using hE.le) hEcap
  have hscalarTestsAtE' :
      2 * etaInfinityValue * HLcap n ≤ 1 ∧
      2 * etaInfinityValue * (Jcap n) ^ 2 ≤ 1 ∧
      2 * etaInfinityValue * E * Hfcap n ≤ Real.sqrt epsilon / 32 ∧
      4 * etaInfinityValue * Real.sqrt E * Jcap n ≤ rho / 10 := by
    simpa [etaInfinityValue, epsilon, mu, ell, rho, Kanc,
      selectedTA1CaptureEtaInfinity, selectedTA1CaptureEpsilon,
      selectedTA1CaptureMu, selectedTA1CaptureRadius,
      selectedTA1CaptureLambda, selectedTA1CaptureKanc,
      selectedStepExponent, selectedAnchorExponent,
      selectedLambdaExponent, selectedQExponent,
      Jcap, Hfcap, HLcap] using hscalarTestsAtE
  rcases hscalarTestsAtE' with
    ⟨hstableLossCap, hstableJacobianCap, hTaylorBudgetCap, hmarginCap⟩
  have hstableLoss : 2 * etaInfinityValue * HL ≤ 1 := by
    calc
      2 * etaInfinityValue * HL ≤ 2 * etaInfinityValue * HLcap n :=
        mul_le_mul_of_nonneg_left hHLupper (by positivity)
      _ ≤ 1 := hstableLossCap
  have hJcapNonneg : 0 ≤ Jcap n := by
    dsimp [Jcap, CJ]
    positivity
  have hJsquare : J ^ 2 ≤ (Jcap n) ^ 2 :=
    (sq_le_sq₀ hJnonneg hJcapNonneg).2 hJupper
  have hstableJacobian : 2 * etaInfinityValue * J ^ 2 ≤ 1 := by
    calc
      2 * etaInfinityValue * J ^ 2 ≤
          2 * etaInfinityValue * (Jcap n) ^ 2 :=
        mul_le_mul_of_nonneg_left hJsquare (by positivity)
      _ ≤ 1 := hstableJacobianCap
  have hTaylorBudget : 2 * Hf * etaInfinityValue * E ≤
      Real.sqrt epsilon / 32 := by
    calc
      2 * Hf * etaInfinityValue * E =
          2 * etaInfinityValue * E * Hf := by ring
      _ ≤ 2 * etaInfinityValue * E * Hfcap n :=
        mul_le_mul_of_nonneg_left hHfupper (by positivity)
      _ ≤ Real.sqrt epsilon / 32 := hTaylorBudgetCap
  have hmargin : 4 * etaInfinityValue * Real.sqrt E * J ≤ rho / 10 := by
    calc
      4 * etaInfinityValue * Real.sqrt E * J ≤
          4 * etaInfinityValue * Real.sqrt E * Jcap n :=
        mul_le_mul_of_nonneg_left hJupper (by positivity)
      _ ≤ rho / 10 := hmarginCap
  have hresult :=
    initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent
    target rankScale Dfield
    data.B data.A data.W data.H data.coreRadius data.step data.epsilonNet
    data.scoreRadius etaKickValue
    etaInfinityValue mu epsilon E delta J HL Hf
    data.hB data.hA data.hW data.hH0 data.hetaKick hmu hepsilon hE
    hInfinity hKick hsmall data.hBcap data.hAcap data.hWcap data.hHcap
    data.hn data.hrank data.htargetCoeff data.hetaKickCap data.sample data.hnet data.hTA1
    hentryRun data.hrhoCap hJdef hHfdef hHLdef hstableLoss hstableJacobian hdelta
    hmargin data.chi data.hcut data.hentryFilter hdriftBudget' hTaylorBudget
    hmoveBudget'
  have hresult' :
      (∀ m ≤ paperHorizon E epsilon (etaInfinityValue * ((n : ℝ) * mu) / 2),
        initializedMMNNPostEntryLoss target etaKickValue etaInfinityValue data.sample m ≤
            epsilon ∨
          (n : ℝ) * mu *
              initializedMMNNPostEntryLoss target etaKickValue etaInfinityValue data.sample m ≤
            initializedMMNNPostEntryGradientSq target etaKickValue etaInfinityValue data.sample m) ∧
      HitsBy (initializedMMNNPostEntryLoss target etaKickValue etaInfinityValue data.sample)
        epsilon (paperHorizon E epsilon (etaInfinityValue * ((n : ℝ) * mu) / 2)) := by
    have hchoiceDirect :
        ∀ m ≤ paperHorizon E epsilon (etaInfinityValue * ((n : ℝ) * mu) / 2),
          initializedMMNNPostEntryLoss target etaKickValue etaInfinityValue data.sample m ≤
              epsilon ∨
            (n : ℝ) * mu *
                initializedMMNNPostEntryLoss target etaKickValue etaInfinityValue data.sample m ≤
              initializedMMNNPostEntryGradientSq target etaKickValue etaInfinityValue data.sample m := by
      intro m hm
      have hcase := hresult.1.1 m hm
      simpa only [initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
        run, initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun] using hcase
    have hhitRun := hresult.1.2
    have hhitDirect :
        HitsBy (initializedMMNNPostEntryLoss target etaKickValue etaInfinityValue data.sample)
          epsilon (paperHorizon E epsilon (etaInfinityValue * ((n : ℝ) * mu) / 2)) := by
      change HitsBy run.postEntryLossTrace epsilon
        (paperHorizon (run.postEntryLossTrace 0) epsilon
          (run.etaInfinity * ((n : ℝ) * mu) / 2)) at hhitRun
      rw [hentryRun, hrunEtaInfinity] at hhitRun
      simpa only [initializedMMNNPostEntryLoss, run, initializedPopulationGradientRun,
        exactPopulationGradientRun, concreteScheduledMMNNRun] using hhitRun
    exact ⟨hchoiceDirect, hhitDirect⟩
  have hgeo : ∃ tau : ℕ,
      tau ≤ paperHorizon E epsilon (etaInfinityValue * ((n : ℝ) * mu) / 2) ∧
      initializedMMNNPostEntryLoss target etaKickValue etaInfinityValue data.sample tau ≤ epsilon ∧
      (∀ t < tau, epsilon <
        initializedMMNNPostEntryLoss target etaKickValue etaInfinityValue data.sample t) ∧
      (∀ t ≤ tau, initializedMMNNPostEntryLoss target
        etaKickValue etaInfinityValue data.sample t ≤
          Real.exp (-(etaInfinityValue * ((n : ℝ) * mu) / 2) * (t : ℝ)) * E) := by
    simpa only [initializedMMNNPostEntryLoss, run, initializedPopulationGradientRun,
      exactPopulationGradientRun, concreteScheduledMMNNRun] using hresult.2
  have hrhoNonneg : 0 ≤ rho := by
    dsimp [rho, selectedTA1CaptureRadius]
    exact paperStoppedRadius_nonneg E epsilon ((n : ℝ) * mu)
  have hmarginLeft : 0 ≤ 4 * etaInfinityValue * Real.sqrt E * J := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hInfinity.le) (Real.sqrt_nonneg _))
      hJnonneg
  have hmarginSquare :
      (4 * etaInfinityValue * Real.sqrt E * J) ^ 2 ≤ (rho / 10) ^ 2 :=
    (sq_le_sq₀ hmarginLeft (div_nonneg hrhoNonneg (by norm_num))).mpr hmargin
  have hstepScalar :
      4 * etaInfinityValue ^ 2 * (2 * J ^ 2 * E) ≤ (rho / 10) ^ 2 := by
    have hterm : 0 ≤ etaInfinityValue ^ 2 * E * J ^ 2 := by positivity
    have hmarginSquare' :
        16 * etaInfinityValue ^ 2 * E * J ^ 2 ≤ (rho / 10) ^ 2 := by
      have hsqrt : (Real.sqrt E) ^ 2 = E := Real.sq_sqrt hEpos.le
      calc
        _ = 16 * etaInfinityValue ^ 2 * (Real.sqrt E) ^ 2 * J ^ 2 := by
          conv_lhs => rw [← hsqrt]
        _ = (4 * etaInfinityValue * Real.sqrt E * J) ^ 2 := by ring
        _ ≤ (rho / 10) ^ 2 := hmarginSquare
    nlinarith [hmarginSquare', hterm]
  have hscalar : selectedTA1ScheduledPrefixScalarMargins target n zeta Keff Ktgt Ksh
      deltaExp Dfield E := by
    change
      (0 < etaInfinityValue ∧ etaInfinityValue < etaKickValue) ∧
        (4 * etaInfinityValue ^ 2 * (2 * J ^ 2 * E) ≤ (rho / 10) ^ 2 ∧
          2 * etaInfinityValue * populationLossDirectionalRegularityBound E J Hf ≤ 1)
    exact ⟨⟨hInfinity, hKick⟩, ⟨hstepScalar, hstableLoss⟩⟩
  refine ⟨?_, ?_⟩
  · exact ⟨by simpa [epsilon, mu, etaKickValue, etaInfinityValue,
        selectedTA1CaptureEpsilon, selectedTA1CaptureMu,
        selectedTA1CaptureKick, selectedTA1CaptureEtaInfinity,
        selectedTA1CaptureLambda] using hresult'.1,
      ⟨by simpa [epsilon, mu, etaKickValue, etaInfinityValue,
        selectedTA1CaptureEpsilon, selectedTA1CaptureMu,
        selectedTA1CaptureKick, selectedTA1CaptureEtaInfinity,
        selectedTA1CaptureLambda] using hresult'.2,
        hscalar⟩⟩
  · simpa [epsilon, mu, etaKickValue, etaInfinityValue,
      selectedTA1CaptureEpsilon, selectedTA1CaptureMu, selectedTA1CaptureKick,
      selectedTA1CaptureEtaInfinity, selectedTA1CaptureLambda] using hgeo

#print axioms eventually_initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_selectedTA1NetSchedule

set_option maxHeartbeats 4000000 in
/-- The selected schedule closes capture from the analytic-net and TA1 events,
without the older strict source-alignment core. The existing scalar proof is
shared with the compatibility theorem below. -/
theorem eventually_initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_selectedTA1NetSchedule
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ E, selectedTA1CaptureEpsilon n zeta < E → E ≤ energyCap →
        ∀ data : SelectedTA1ScheduledNetCaptureData target n zeta Keff Ktgt Ksh
          deltaExp Dfield E,
          (∀ m ≤ paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2),
            initializedMMNNPostEntryLoss target
                (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m ≤
                selectedTA1CaptureEpsilon n zeta ∨
              (n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp *
                initializedMMNNPostEntryLoss target
                  (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                  (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m ≤
                initializedMMNNPostEntryGradientSq target
                  (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                  (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m) ∧
          (HitsBy
            (initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample)
            (selectedTA1CaptureEpsilon n zeta)
            (paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2)) ∧
          selectedTA1ScheduledPrefixScalarMargins target n zeta Keff Ktgt Ksh
            deltaExp Dfield E) := by
  have h := eventually_initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_selectedTA1NetSchedule
    target hzeta hKeff hKtgt hKsh hdeltaExp hDfield henergyCap htarget
  filter_upwards [h] with n hn
  intro E hE hcap data
  exact (hn E hE hcap data).1


#print axioms eventually_initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_selectedTA1NetSchedule

set_option maxHeartbeats 4000000 in
/-- For all sufficiently large widths, the manuscript-selected TA1 schedule
closes initialized capture from the analytic and event inputs in
`SelectedTA1FixedRateScheduledCaptureData`. The schedule supplies `delta ≤ mu/8`, the
finite-horizon drift budget, and the kernel-motion fit. This version also
exposes the pointwise finite-prefix capture-or-PL alternative; no unconditional
capture or probability estimate is asserted here. -/
theorem eventually_initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_selectedTA1Schedule
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ E, selectedTA1CaptureEpsilon n zeta < E → E ≤ energyCap →
        ∀ data : SelectedTA1FixedRateScheduledCaptureData target n zeta Keff Ktgt Ksh
          deltaExp Dfield E,
          (∀ m ≤ paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2),
            initializedMMNNPostEntryLoss target
                (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m ≤
                selectedTA1CaptureEpsilon n zeta ∨
              (n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp *
                initializedMMNNPostEntryLoss target
                  (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                  (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m ≤
                initializedMMNNPostEntryGradientSq target
                  (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                  (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m) ∧
          (HitsBy
            (initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample)
            (selectedTA1CaptureEpsilon n zeta)
            (paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2)) ∧
          selectedTA1ScheduledPrefixScalarMargins target n zeta Keff Ktgt Ksh
            deltaExp Dfield E) := by
  have h := eventually_initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_selectedTA1NetSchedule
    target hzeta hKeff hKtgt hKsh hdeltaExp hDfield henergyCap htarget
  filter_upwards [h] with n hn
  intro E hE hcap data
  exact hn E hE hcap data.toNetData

/-- The original selected-schedule interface is retained as a projection of
the stronger capture-or-PL, hitting, and scalar-margin result. -/
theorem eventually_initializedPostEntry_captureBy_paperHorizon_of_selectedTA1FixedRateSchedule
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ E, selectedTA1CaptureEpsilon n zeta < E → E ≤ energyCap →
        ∀ data : SelectedTA1FixedRateScheduledCaptureData target n zeta Keff Ktgt Ksh
          deltaExp Dfield E,
          HitsBy
            (initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample)
            (selectedTA1CaptureEpsilon n zeta)
            (paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2)) ∧
          selectedTA1ScheduledPrefixScalarMargins target n zeta Keff Ktgt Ksh
            deltaExp Dfield E := by
  have hstrong := eventually_initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_selectedTA1Schedule
    target hzeta hKeff hKtgt hKsh hdeltaExp hDfield henergyCap htarget
  filter_upwards [hstrong] with n hn
  intro E hE hEcap data
  exact (hn E hE hEcap data).2

/-- Net-only selected capture reaches the width-only logarithmic horizon.
The proof reuses the same scalar horizon comparison as the older interface. -/
theorem eventually_initializedPostEntry_captureBy_selectedLogarithmicHorizon_of_selectedTA1NetSchedule
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ E, selectedTA1CaptureEpsilon n zeta < E → E ≤ energyCap →
        ∀ data : SelectedTA1ScheduledNetCaptureData target n zeta Keff Ktgt Ksh
          deltaExp Dfield E,
          HitsBy
            (initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample)
            (selectedTA1CaptureEpsilon n zeta)
            (logarithmicHorizon n
              (selectedTimeExponent
                (selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp)
                (selectedQExponent zeta Keff deltaExp)
                (selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp) deltaExp)) := by
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp
  let Kanc := selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp
  have hQ : 0 < Q := by
    dsimp [Q]
    exact selectedQExponent_pos hzeta.le hKeff hdeltaExp
  have hlam : 0 < lambda := by
    dsimp [lambda, selectedTA1CaptureLambda]
    exact selectedLambdaExponent_pos hzeta.le hKtgt hKsh hdeltaExp
  have hKanc : 0 ≤ Kanc := by
    dsimp [Kanc, selectedTA1CaptureKanc, selectedTA1CaptureLambda]
    exact (show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_left 1 _)
  have hcapture :=
    eventually_initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_selectedTA1NetSchedule
      target hzeta hKeff hKtgt hKsh hdeltaExp hDfield henergyCap htarget
  have hhorizon := eventually_selected_paperHorizon_succ_le_selectedLogarithmicHorizon
    Kanc Q lambda deltaExp zeta energyCap hKanc hQ hlam hdeltaExp hzeta henergyCap
  have hrate := eventually_selected_stopped_rate_controls
    (r := 1) (1 : ℝ) Kanc Q lambda deltaExp
    (by norm_num) (by norm_num) hKanc hQ hlam hdeltaExp
  filter_upwards [hcapture, hhorizon, hrate] with n hcapture hhorizon hrate
  rcases hrate with ⟨_, hetaInfinity, _, hnmu, _, _⟩
  intro E hE hEcap data
  have hepsilon : 0 < selectedTA1CaptureEpsilon n zeta := hhorizon.1
  have hratePos : 0 <
      selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
        ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2 := by
    dsimp [selectedTA1CaptureEtaInfinity, selectedTA1CaptureKanc,
      selectedTA1CaptureMu, Q, lambda]
    exact div_pos (mul_pos hetaInfinity hnmu) (by norm_num)
  have hpaper := (hcapture E hE hEcap data).2.1
  rcases hpaper with ⟨t, ht, hloss⟩
  have hmono : paperHorizon E (selectedTA1CaptureEpsilon n zeta)
      (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
        ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2) ≤
      paperHorizon energyCap (selectedTA1CaptureEpsilon n zeta)
        (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
          ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2) := by
    exact paperHorizon_mono_of_target_lt hepsilon hE hEcap hratePos
  have hhorizon' : paperHorizon energyCap (selectedTA1CaptureEpsilon n zeta)
      (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
        ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2) <
      logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp) := by
    simpa [Q, lambda, Kanc, selectedTA1CaptureEpsilon,
      selectedTA1CaptureEtaInfinity, selectedTA1CaptureMu,
      selectedTA1CaptureKanc, selectedTA1CaptureLambda] using hhorizon.2.2.2
  have hsource : paperHorizon E (selectedTA1CaptureEpsilon n zeta)
      (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
        ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2) <
      logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp) :=
    Nat.lt_of_le_of_lt hmono hhorizon'
  exact ⟨t, Nat.le_trans ht (Nat.le_of_lt hsource), hloss⟩


#print axioms eventually_initializedPostEntry_captureBy_selectedLogarithmicHorizon_of_selectedTA1NetSchedule

/-- The selected TA1 capture composes with the paper's scalar horizon ledger:
under the same explicit capture data, its sample-dependent first-hitting
horizon is bounded by the width-only logarithmic horizon from `thm: main`.
This removes the iteration-count comparison as a separate premise; it does
not construct or probability-charge `SelectedTA1FixedRateScheduledCaptureData`. -/
theorem eventually_initializedPostEntry_captureBy_selectedLogarithmicHorizon_of_selectedTA1Schedule
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ E, selectedTA1CaptureEpsilon n zeta < E → E ≤ energyCap →
        ∀ data : SelectedTA1FixedRateScheduledCaptureData target n zeta Keff Ktgt Ksh
          deltaExp Dfield E,
          HitsBy
            (initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample)
            (selectedTA1CaptureEpsilon n zeta)
            (logarithmicHorizon n
              (selectedTimeExponent
                (selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp)
                (selectedQExponent zeta Keff deltaExp)
                (selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp) deltaExp)) := by
  have h := eventually_initializedPostEntry_captureBy_selectedLogarithmicHorizon_of_selectedTA1NetSchedule
    target hzeta hKeff hKtgt hKsh hdeltaExp hDfield henergyCap htarget
  filter_upwards [h] with n hn
  intro E hE hcap data
  exact hn E hE hcap data.toNetData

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

#print axioms eventually_initializedPostEntry_captureBy_paperHorizon_of_selectedTA1Schedule
#print axioms eventually_initializedPostEntry_captureBy_paperHorizon_of_selectedTA1FixedRateSchedule
#print axioms
  eventually_initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_selectedTA1Schedule
#print axioms
  eventually_initializedPostEntry_captureBy_selectedLogarithmicHorizon_of_selectedTA1Schedule

/-- The strict-reference reconstruction scale used by the companion
half-ridge constructor cannot be scheduled at the selected loss tolerance.
Indeed, `delta ≤ sqrt(epsilon) / 128` makes its budget's right side at most
`epsilon^2 / 8192`, which vanishes, while the left side stays at least
`4 * zeta` for fixed positive `zeta`. Use the absolute-component constructor
instead of trying to calibrate this impossible branch. -/
theorem eventually_not_selectedTA1CaptureReconstructionBudget
    {zeta : ℝ} (hzeta : 0 < zeta) :
    ∀ᶠ n : ℕ in atTop,
      ∀ delta : ℝ, 0 ≤ delta →
        delta ≤ Real.sqrt (selectedTA1CaptureEpsilon n zeta) / 128 →
        ¬ (2 * zeta * 2 + 2 * zeta ^ 2 ≤
          2 * delta ^ 2 * selectedTA1CaptureEpsilon n zeta) := by
  have hepsilonTendsto :
      Tendsto (fun n : ℕ ↦ selectedTA1CaptureEpsilon n zeta) atTop (𝓝 0) := by
    simpa only [selectedTA1CaptureEpsilon] using
      (tendsto_logarithmicTailTolerance_zero hzeta)
  have hcutoffPos : 0 < Real.sqrt (32768 * zeta) :=
    Real.sqrt_pos.2 (by positivity)
  have hepsilonSmall : ∀ᶠ n : ℕ in atTop,
      selectedTA1CaptureEpsilon n zeta < Real.sqrt (32768 * zeta) :=
    hepsilonTendsto.eventually (Iio_mem_nhds hcutoffPos)
  filter_upwards [eventually_gt_atTop 1, hepsilonSmall] with n hn hepsilonSmall
  intro delta hdelta hdeltaScale hbudget
  let epsilon := selectedTA1CaptureEpsilon n zeta
  have hepsilonPos : 0 < epsilon := by
    dsimp [epsilon, selectedTA1CaptureEpsilon]
    exact logarithmicTailTolerance_pos hn zeta
  have hdeltaSq : delta ^ 2 ≤ (Real.sqrt epsilon / 128) ^ 2 :=
    (sq_le_sq₀ hdelta (by positivity)).2 hdeltaScale
  have hdeltaSq' : delta ^ 2 ≤ epsilon / 16384 := by
    calc
      delta ^ 2 ≤ (Real.sqrt epsilon / 128) ^ 2 := hdeltaSq
      _ = epsilon / 16384 := by
        rw [div_pow, Real.sq_sqrt hepsilonPos.le]
        norm_num
  have hbudgetRhs : 2 * delta ^ 2 * epsilon ≤ epsilon ^ 2 / 8192 := by
    calc
      2 * delta ^ 2 * epsilon ≤ 2 * (epsilon / 16384) * epsilon := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdeltaSq' (by norm_num)) hepsilonPos.le
      _ = epsilon ^ 2 / 8192 := by ring
  have hepsilonSq : epsilon ^ 2 < 32768 * zeta := by
    have hsq : epsilon ^ 2 < (Real.sqrt (32768 * zeta)) ^ 2 :=
      (sq_lt_sq₀ hepsilonPos.le (Real.sqrt_nonneg _)).2 hepsilonSmall
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hbudgetLhs : 4 * zeta ≤ 2 * zeta * 2 + 2 * zeta ^ 2 := by
    nlinarith [sq_nonneg zeta]
  have hbudget' : 4 * zeta + 2 * zeta ^ 2 ≤ 2 * delta ^ 2 * epsilon := by
    nlinarith [hbudget]
  have hstrict : epsilon ^ 2 / 8192 < 4 * zeta := by nlinarith
  linarith

/-- The manuscript's selected exponents place the two algebraic entry-ledger
terms strictly below the loss scale, and leave a positive margin for the
log-log factor in the target-parametrix term. -/
theorem selectedTA1EntryExponentMargins
    {zeta Keff Ktgt Ksh deltaExp : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hdeltaExp : 0 < deltaExp) :
    (-2 * selectedQExponent zeta Keff deltaExp / 3 + Keff + zeta =
        -2 * deltaExp / 3) ∧
      (-selectedQExponent zeta Keff deltaExp + Keff + zeta =
        -(zeta / 2 + Keff / 2 + deltaExp)) ∧
      0 < zeta / 2 + Keff / 2 + deltaExp ∧
      (-selectedLambdaExponent zeta Ktgt Ksh deltaExp + Ktgt + zeta ≤
        -deltaExp) := by
  have hQ : selectedQExponent zeta Keff deltaExp =
      (3 / 2) * (zeta + Keff) + deltaExp := rfl
  have hlambda : zeta + Ktgt + deltaExp ≤
      selectedLambdaExponent zeta Ktgt Ksh deltaExp := by
    unfold selectedLambdaExponent
    exact le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hQ]
    ring
  · rw [hQ]
    ring
  · positivity
  · linarith

set_option maxHeartbeats 4000000 in
/-- The actual-entry constructor exports the least hit, its geometric prefix,
and the source-index horizon reserve, without caller-supplied scalar budgets. -/
theorem eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp) (hDfield : 0 < Dfield)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let R := selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n Dfield)
      let W := fullEntryGaussianOuterThreshold n r (logarithmicTailTolerance n Dfield)
      let kick := selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp
      let late := selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp
      ∀ (d L netN : ℕ) (radius step accuracy : ℝ) (chi : ℝ → ℝ),
        TeXSmoothSpectralCutoff chi →
        ∀ z : InitializationCoordinate n r → ℝ,
          z ∈ initializationPostKickAnalyticCurveNetGoodEvent
            n r d L netN B B W B radius step accuracy →
          z ∈ initializationPostKickTA1InputGoodEvent R Dfield target n →
          ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
            ((initializedPopulationGradientRun target kick late z).postEntryTrajectory 0)
            chi (selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp)
            (residualL2 (decodeInitialization z).1
              ((initializedPopulationGradientRun target kick late z).postEntryTrajectory 0)
              target.continuous_eval)‖ ≤
              Real.sqrt (selectedTA1CaptureEpsilon n zeta) / 32 →
          initializedMMNNPostEntryLoss target kick late z 0 ≤ 2 →
          let loss := initializedMMNNPostEntryLoss target kick late z
          let epsilon := selectedTA1CaptureEpsilon n zeta
          let rate := late * ((n : ℝ) *
            selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2
          ∃ tau : ℕ,
            tau ≤ paperHorizon (loss 0) epsilon rate ∧
            tau + 1 ≤ logarithmicHorizon n (selectedTimeExponent
              (selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp)
              (selectedQExponent zeta Keff deltaExp)
              (selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp) deltaExp) ∧
            loss tau ≤ epsilon ∧
            (∀ t < tau, epsilon < loss t) ∧
            (∀ t ≤ tau, loss t ≤ Real.exp (-rate * (t : ℝ)) * loss 0) := by
  let R := selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp
  let lambda := selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp
  have hQ := selectedQExponent_pos hzeta.le hKeff hdelta
  have hlam : 0 < lambda := selectedLambdaExponent_pos hzeta.le hKtgt hKsh hdelta
  have hanc : 1 ≤ selectedAnchorExponent lambda := le_max_left _ _
  have hR : 2 ≤ R := by
    dsimp [R, selectedTA1CaptureRankScale, selectedRankExponent]
    change 2 ≤ 4 * selectedAnchorExponent lambda +
      3 * selectedQExponent zeta Keff deltaExp + 3 * lambda + zeta + deltaExp
    linarith
  have hcapture :=
    eventually_initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_selectedTA1NetSchedule
      target hzeta hKeff hKtgt hKsh hdelta hDfield (by norm_num : (0 : ℝ) < 2) htarget
  have hhorizon := eventually_selected_paperHorizon_succ_le_selectedLogarithmicHorizon
    (selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp)
    (selectedQExponent zeta Keff deltaExp) lambda deltaExp zeta 2
    ((by norm_num : (0 : ℝ) ≤ 1).trans hanc) hQ hlam hdelta hzeta (by norm_num)
  have hcontrols := eventually_selected_stopped_rate_controls
    (r := 1) (1 : ℝ) (selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp)
    (selectedQExponent zeta Keff deltaExp) lambda deltaExp
    (by norm_num) (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans hanc) hQ hlam hdelta
  have hradius := eventually_selectedTA1CaptureRadius_le_width
    hzeta hKeff hKtgt hKsh hdelta (by norm_num : (0 : ℝ) < 2)
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) hDfield.le
  have hW := eventually_fullEntryGaussianOuterThreshold_logarithmicRank_le_two hR hDfield
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hkick := eventually_abs_etaKick_logKick_le_one_fiftieth R lambda
  have hcoeff : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop target.coefficientSum)
  filter_upwards [hcapture, hradius, hB, hW, hrank, hkick, hcoeff,
    eventually_ge_atTop (40 : ℕ), hhorizon, hcontrols]
      with n hc hr hb hw hrank hk ht hn hh hcRate
  dsimp only
  intro d L netN radius step accuracy chi hcut z hnet hTA1 hfilter hentry
  let E := initializedMMNNPostEntryLoss target
    (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
    (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) z 0
  have hh' : paperHorizon 2 (selectedTA1CaptureEpsilon n zeta)
      (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
        ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2) + 1 ≤
      logarithmicHorizon n (selectedTimeExponent
        (selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp)
        (selectedQExponent zeta Keff deltaExp) lambda deltaExp) := by
    simpa only [selectedTA1CaptureEpsilon, selectedTA1CaptureEtaInfinity,
      selectedTA1CaptureMu, selectedTA1CaptureKanc, lambda] using hh.2.2.2
  by_cases he : E ≤ selectedTA1CaptureEpsilon n zeta
  · refine ⟨0, Nat.zero_le _, ?_, he, ?_, ?_⟩
    · exact (Nat.succ_le_succ (Nat.zero_le _)).trans hh'
    · intro t ht0
      omega
    · intro t ht0
      have : t = 0 := by omega
      subst t
      simp
  have he' : selectedTA1CaptureEpsilon n zeta < E := lt_of_not_ge he
  have hB0 : 0 ≤ fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n Dfield) := Real.sqrt_nonneg _
  have hW0 : 0 ≤ fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n Dfield) := Real.sqrt_nonneg _
  have hkick0 : 0 ≤ selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp := by
    dsimp [selectedTA1CaptureKick, etaKick]
    positivity
  have hkick1 : selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp ≤ 1 := by
    have h := le_trans (le_abs_self _) hk
    change selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp ≤ 1 / 50 at h
    linarith
  let data : SelectedTA1ScheduledNetCaptureData target n zeta Keff Ktgt Ksh
      deltaExp Dfield E :=
    { d := d, L := L, netN := netN
      B := fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n Dfield)
      A := fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n Dfield)
      H := fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n Dfield)
      W := fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n Dfield)
      coreRadius := radius, step := step, epsilonNet := accuracy, scoreRadius := 0
      hB := hB0, hA := hB0, hH0 := hB0, hW := hW0, hetaKick := hkick0
      hBcap := hb, hAcap := hb, hHcap := hb, hWcap := hw
      hn := hn, hrank := hrank, htargetCoeff := ht, hetaKickCap := hkick1
      sample := z, hnet := hnet, hTA1 := hTA1, hentry := rfl
      hrhoCap := hr E he' hentry, chi := chi, hcut := hcut
      hentryFilter := hfilter.trans (by
        have h := Real.sqrt_nonneg (selectedTA1CaptureEpsilon n zeta)
        linarith) }
  rcases (hc E he' hentry data).2 with ⟨tau, htau, hhit, hbefore, hgeo⟩
  have hratePos : 0 < selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
      ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2 := by
    rcases hcRate with ⟨_, hlate, _, hnmu, _, _⟩
    exact div_pos (mul_pos hlate hnmu) (by norm_num)
  have hmono := paperHorizon_mono_of_target_lt hh.1 he' hentry hratePos
  refine ⟨tau, htau, ?_, hhit, hbefore, hgeo⟩
  exact (Nat.succ_le_succ (htau.trans hmono)).trans hh'


#print axioms eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry

/-- At large widths all scalar fields of the selected capture record follow
from the schedule. On the net/TA1/actual-entry event, no caller-supplied
record, stopped-radius fit, or one-step budget remains. -/
theorem eventually_selectedTA1Capture_of_net_TA1_and_actualEntry
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp) (hDfield : 0 < Dfield)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let R := selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n Dfield)
      let W := fullEntryGaussianOuterThreshold n r (logarithmicTailTolerance n Dfield)
      let kick := selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp
      let late := selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp
      ∀ (d L netN : ℕ) (radius step accuracy : ℝ) (chi : ℝ → ℝ),
        TeXSmoothSpectralCutoff chi →
        ∀ z : InitializationCoordinate n r → ℝ,
          z ∈ initializationPostKickAnalyticCurveNetGoodEvent
            n r d L netN B B W B radius step accuracy →
          z ∈ initializationPostKickTA1InputGoodEvent R Dfield target n →
          ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
            ((initializedPopulationGradientRun target kick late z).postEntryTrajectory 0)
            chi (selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp)
            (residualL2 (decodeInitialization z).1
              ((initializedPopulationGradientRun target kick late z).postEntryTrajectory 0)
              target.continuous_eval)‖ ≤
              Real.sqrt (selectedTA1CaptureEpsilon n zeta) / 32 →
          initializedMMNNPostEntryLoss target kick late z 0 ≤ 2 →
          HitsBy (initializedMMNNPostEntryLoss target kick late z)
            (selectedTA1CaptureEpsilon n zeta)
            (logarithmicHorizon n (selectedTimeExponent
              (selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp)
              (selectedQExponent zeta Keff deltaExp)
              (selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp) deltaExp)) := by
  have h := eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry
    target hzeta hKeff hKtgt hKsh hdelta hDfield htarget
  filter_upwards [h] with n hn
  dsimp only at hn ⊢
  intro d L netN radius step accuracy chi hcut z hnet hTA1 hfilter hentry
  rcases hn d L netN radius step accuracy chi hcut z hnet hTA1 hfilter hentry with
    ⟨tau, _, hbound, hhit, _, _⟩
  exact ⟨tau, by omega, hhit⟩

#print axioms eventually_selectedTA1Capture_of_net_TA1_and_actualEntry

end MMNNTrain
