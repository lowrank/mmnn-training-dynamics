import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFullActualLowFilterRunBridge
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFirstUpdateCorrectionScale
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedNetScoreConditionalAdapter
import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickOutputBiasCorrectionScheduledTail
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Logarithmic scale for the mixed-net amplitude correction

This owner converts the existing pathwise mixed-net amplitude estimate into
the manuscript's first-update `n^(-1/3)` scale.  It leaves the event tolerance,
the deterministic mixed-net pass-off error, and the point-score/event inputs
explicit.  In particular, it does not assert that the probability schedule
supplies these scale hypotheses.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The mixed-net amplitude factor with its source mesh size explicit. -/
def postKickMixedAnalyticCurveNetScheduleCorrectionFactorOnGrid
    (target : RealTrigPolynomial) (K M N₀ D n r Nmesh : ℕ)
    (B A W H epsilon expansion _q Lambda s : ℝ) : ℝ :=
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B A W H expansion
  Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2 +
    (epsilon + ((r : ℝ) * W +
        postKickMixedAnalyticCurveCommonEnvelope target n r d L B A W H step expansion / 3) *
      (2 * postKickMixedAnalyticCurveCommonApproximationError
          target n r d B A W H step expansion +
        postKickMixedAnalyticCurveCommonLipschitz
          target n r d L B A W H step expansion * (4 / (Nmesh : ℝ))))

/-- The manuscript's strict `lambda > 2 Ksh + 1/2` gap makes the population
renewal term in the mixed amplitude bound at most `n^(-2/5)` eventually. -/
theorem eventually_postKickMixedPopulationRenewalFactor_le_width_inv_two_fifths
    {Ksh lambda : ℝ} (hgap : 1 / 2 < lambda - 2 * Ksh) :
    ∀ᶠ n : ℕ in atTop,
      let ell := Real.log (n : ℝ)
      Real.exp (-((ell ^ lambda / (2 * ell ^ (2 * Ksh))) ^ 2 / 6)) / 2 ≤
        (n : ℝ) ^ (-(2 : ℝ) / 5) := by
  let beta : ℝ := lambda - 2 * Ksh
  let p : ℝ := 2 * beta - 1
  have hp : 0 < p := by dsimp [p, beta]; linarith
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ)) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp hlog
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),
    hpow.eventually (eventually_ge_atTop (48 / 5 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hlogone hpowlarge hn
  dsimp only
  let ell : ℝ := Real.log (n : ℝ)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hell : 0 < ell := by dsimp [ell]; linarith
  have hratio : ell ^ lambda / (2 * ell ^ (2 * Ksh)) = ell ^ beta / 2 := by
    calc
      ell ^ lambda / (2 * ell ^ (2 * Ksh)) =
          (ell ^ lambda / ell ^ (2 * Ksh)) / 2 := by ring
      _ = ell ^ (lambda - 2 * Ksh) / 2 := by
        rw [Real.rpow_sub hell lambda (2 * Ksh)]
      _ = ell ^ beta / 2 := by dsimp [beta]
  have hpowSquare : (ell ^ beta) ^ 2 = ell ^ (2 * beta) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hell.le]
    congr 1
    ring
  have hpowSplit : ell ^ (2 * beta) = ell ^ p * ell := by
    rw [show 2 * beta = p + 1 by dsimp [p]; ring,
      Real.rpow_add hell, Real.rpow_one]
  have hlargePower : (48 / 5 : ℝ) * ell ≤ ell ^ (2 * beta) := by
    rw [hpowSplit]
    exact mul_le_mul_of_nonneg_right hpowlarge hell.le
  have hexponent :
      (ell ^ lambda / (2 * ell ^ (2 * Ksh)) ) ^ 2 / 6 =
        ell ^ (2 * beta) / 24 := by
    rw [hratio, div_pow, hpowSquare]
    ring
  have hexpCompare :
      Real.exp (-(ell ^ (2 * beta) / 24)) ≤ Real.exp (-(2 * ell / 5)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hlargePower]
  have hhalf : Real.exp (-(ell ^ (2 * beta) / 24)) / 2 ≤
      Real.exp (-(ell ^ (2 * beta) / 24)) := by
    apply div_le_self (Real.exp_nonneg _) (by norm_num)
  have hnPower : Real.exp (-(2 * ell / 5)) =
      (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    rw [Real.rpow_def_of_pos hnreal]
    congr 1
    dsimp only [ell]
    ring
  calc
    Real.exp (-((ell ^ lambda / (2 * ell ^ (2 * Ksh))) ^ 2 / 6)) / 2 =
        Real.exp (-(ell ^ (2 * beta) / 24)) / 2 := by rw [hexponent]
    _ ≤ Real.exp (-(ell ^ (2 * beta) / 24)) := hhalf
    _ ≤ Real.exp (-(2 * ell / 5)) := hexpCompare
    _ = (n : ℝ) ^ (-(2 : ℝ) / 5) := hnPower

/-- The scalar tail of the mixed-net amplitude argument, shared by the
full-entry and envelope-based population-kernel routes. -/
theorem norm_initializationPostFirstKickOutputAmplitudeCorrection_le_n_inv_third_of_mixedNetScheduleFactor
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {n r Nmesh : ℕ} {lambda Ksh : ℝ}
    (hnlarge : 2 ≤ n)
    (_hNmesh : 0 < Nmesh)
    {B A W H epsilon q : ℝ}
    (hepsilonScale : epsilon ≤ (n : ℝ) ^ (-(2 : ℝ) / 5))
    (hgrid :
      let ell := Real.log (n : ℝ)
      let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
      let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B A W H (ell ^ lambda)
      ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
          target n r d L B A W H step (ell ^ lambda) / 3) *
        (2 * postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step (ell ^ lambda) +
          postKickMixedAnalyticCurveCommonLipschitz
            target n r d L B A W H step (ell ^ lambda) *
              (4 / (Nmesh : ℝ))) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5))
    (hscale :
      3 * Real.log (n : ℝ) *
        (Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda / (n : ℝ) +
          3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda /
            (n : ℝ) ^ ((2 : ℝ) / 5)) ≤ (n : ℝ) ^ (-(1 : ℝ) / 3))
    (hrenewal :
      Real.exp (-(((Real.log (n : ℝ)) ^ lambda /
          (2 * (Real.log (n : ℝ)) ^ (2 * Ksh))) ^ 2 / 6)) / 2 ≤
        (n : ℝ) ^ (-(2 : ℝ) / 5))
    {z : InitializationCoordinate n r → ℝ}
    (hAmp :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r ((Real.log (n : ℝ)) ^ lambda)) z‖ ≤
        |etaKick n r ((Real.log (n : ℝ)) ^ lambda)| * (n : ℝ) *
          postKickMixedAnalyticCurveNetScheduleCorrectionFactorOnGrid
            target K M N₀ Dnet n r Nmesh B A W H epsilon
              ((Real.log (n : ℝ)) ^ lambda) q
              ((Real.log (n : ℝ)) ^ lambda) ((Real.log (n : ℝ)) ^ Ksh) *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖)
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ 3 * Real.log (n : ℝ)) :
    ‖initializationPostFirstKickOutputAmplitudeCorrection target
      (etaKick n r ((Real.log (n : ℝ)) ^ lambda)) z‖ ≤
        (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  let ell := Real.log (n : ℝ)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hellpos : 0 < ell := by
    dsimp [ell]
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hneg : (n : ℝ) ^ (-(2 : ℝ) / 5) =
      1 / (n : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [show -(2 : ℝ) / 5 = -((2 : ℝ) / 5) by ring,
      Real.rpow_neg hnreal.le, ← one_div]
  have hscaleInv : (n : ℝ) ^ (-(2 : ℝ) / 5) ≤
      1 / (n : ℝ) ^ ((2 : ℝ) / 5) := by rw [hneg]
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B A W H
    (ell ^ lambda)
  let F := postKickMixedAnalyticCurveNetScheduleCorrectionFactorOnGrid
    target K M N₀ Dnet n r Nmesh B A W H epsilon
      (ell ^ lambda) q (ell ^ lambda) (ell ^ Ksh)
  have hF : F ≤ 3 / (n : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp only [F, postKickMixedAnalyticCurveNetScheduleCorrectionFactorOnGrid,
      d, L, step]
    have hpowKsh : (ell ^ Ksh) ^ 2 = ell ^ (2 * Ksh) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hellpos.le]
      congr 1
      ring
    have hrenewal' :
        Real.exp (-((ell ^ lambda / (2 * (ell ^ Ksh) ^ 2)) ^ 2 / 6)) / 2 ≤
          1 / (n : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [hpowKsh]
      exact hrenewal.trans hscaleInv
    have hepsilon' := hepsilonScale.trans hscaleInv
    have hgrid' := hgrid.trans hscaleInv
    have hgridR :
        ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
            target n r d L B A W H step (ell ^ lambda) / 3) *
          (2 * postKickMixedAnalyticCurveCommonApproximationError
              target n r d B A W H step (ell ^ lambda) +
            postKickMixedAnalyticCurveCommonLipschitz
              target n r d L B A W H step (ell ^ lambda) *
                (4 / (Nmesh : ℝ))) ≤ 1 / (n : ℝ) ^ ((2 : ℝ) / 5) := by
      simpa only [ell, d, L, step] using hgrid'
    dsimp only [d, L, step] at hgridR
    calc
      _ ≤ 1 / (n : ℝ) ^ ((2 : ℝ) / 5) +
          (1 / (n : ℝ) ^ ((2 : ℝ) / 5) + 1 / (n : ℝ) ^ ((2 : ℝ) / 5)) :=
        add_le_add hrenewal' (add_le_add hepsilon' hgridR)
      _ = 3 / (n : ℝ) ^ ((2 : ℝ) / 5) := by ring
  have hAmp' :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
          (etaKick n r (ell ^ lambda)) z‖ ≤
        |etaKick n r (ell ^ lambda)| * (n : ℝ) * F *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ := by
    simpa only [F, postKickMixedAnalyticCurveNetScheduleCorrectionFactorOnGrid,
      ell, d, L, step] using hAmp
  have hFresidual : F *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤
      (3 / (n : ℝ) ^ ((2 : ℝ) / 5)) * (3 * ell) :=
    mul_le_mul hF hresidual (norm_nonneg _) (by positivity)
  have hetaNonneg : 0 ≤ etaKick n r (ell ^ lambda) := by
    unfold etaKick
    positivity
  have hetaN : |etaKick n r (ell ^ lambda)| * (n : ℝ) =
      Real.sqrt (r : ℝ) * ell ^ lambda := by
    calc
      |etaKick n r (ell ^ lambda)| * (n : ℝ) =
          etaKick n r (ell ^ lambda) * (n : ℝ) := by rw [abs_of_nonneg hetaNonneg]
      _ = (n : ℝ) * etaKick n r (ell ^ lambda) := by ring
      _ = Real.sqrt (r : ℝ) * ell ^ lambda := width_mul_etaKick _ (by omega)
  let Aη := Real.sqrt (r : ℝ) * ell ^ lambda
  let Npow := (n : ℝ) ^ ((2 : ℝ) / 5)
  have hAη : 0 ≤ Aη := by dsimp [Aη]; positivity
  have hscale' :
      3 * ell * (Aη / (n : ℝ) + 3 * Aη / Npow) ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    simpa only [Aη, Npow, ell, Real.rpow_one, mul_assoc] using hscale
  have hfinal : 9 * ell * Aη / Npow ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hfirst : 0 ≤ 3 * ell * (Aη / (n : ℝ)) := by positivity
    have hthird : 3 * ell * (3 * Aη / Npow) = 9 * ell * Aη / Npow := by ring
    rw [show 3 * ell * (Aη / (n : ℝ) + 3 * Aη / Npow) =
      3 * ell * (Aη / (n : ℝ)) + 9 * ell * Aη / Npow by rw [← hthird]; ring]
      at hscale'
    linarith
  calc
    ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r (ell ^ lambda)) z‖ ≤
      |etaKick n r (ell ^ lambda)| * (n : ℝ) * F *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := hAmp'
    _ = Aη * (F * ‖residualL2 (decodeInitialization z).1
        (decodeInitialization z).2 target.continuous_eval‖) := by
      rw [hetaN]
      ring
    _ ≤ Aη * ((3 / Npow) * (3 * ell)) :=
      mul_le_mul_of_nonneg_left hFresidual hAη
    _ = 9 * ell * Aη / Npow := by
      dsimp only [Npow]
      ring
    _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := hfinal

/-- Under the logarithmic-rank schedule, the existing mixed-net theorem
produces an `n^(-1/3)` amplitude correction whenever its three relative-error
pieces have the indicated `n^(-2/5)` scales and the initialized residual is
`O(log n)`.  The event and its score/geometry assumptions remain explicit.

The `gridScale` premise is the actual deterministic pass-off term used by the
mixed-net amplitude theorem (with its `n - 1` source mesh); the separate
finer-mesh probability calibration is not substituted for it here. -/
theorem eventually_outputAmplitudeCorrection_le_n_inv_third_of_mixedNetScoreScale
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {R lambda Ksh : ℝ} (hR : 0 ≤ R) (hlambda : 0 ≤ lambda)
    (hgap : 1 / 2 < lambda - 2 * Ksh) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      ∀ (B A W H epsilon q : ℝ)
        (z : InitializationCoordinate n r → ℝ),
        2 ≤ n →
        0 ≤ B → 0 ≤ A → 0 ≤ W → 0 ≤ H →
        0 ≤ epsilon → epsilon ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) →
        0 ≤ q →
        (let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
         let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
         let step := postKickMixedAnalyticCurveCanonicalStep
           target n r L B A W H (ell ^ lambda)
         ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
             target n r d L B A W H step (ell ^ lambda) / 3) *
           (2 * postKickMixedAnalyticCurveCommonApproximationError
               target n r d B A W H step (ell ^ lambda) +
             postKickMixedAnalyticCurveCommonLipschitz
               target n r d L B A W H step (ell ^ lambda) *
                 (4 / ((n - 1 : ℕ) : ℝ))) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5)) →
        2 ≤ ell ^ Ksh →
        8 * (ell ^ Ksh) ^ 2 ≤ ell ^ lambda →
        ell ^ lambda / ell ^ Ksh ≤
          Real.sqrt ((r : ℝ) * (ell ^ lambda) ^ 2 * q) / Real.sqrt (r : ℝ) →
        Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
            Real.sqrt (r : ℝ) ≤ ell ^ Ksh →
        z ∈ initializationPostKickMixedNetScoreGoodEvent target n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) B A W H
          (postKickMixedAnalyticCurveCanonicalStep target n r
            (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
            B A W H (ell ^ lambda)) epsilon (ell ^ lambda) q →
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤ 3 * ell →
        ‖initializationPostFirstKickOutputAmplitudeCorrection target
          (etaKick n r (ell ^ lambda)) z‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hscale := eventually_firstUpdateCorrection_sum_le_n_inv_third_of_logarithmicSchedule
    (R := R) (lambda := lambda) (d := 1) (C := 3)
      hR hlambda (by norm_num) (by norm_num)
  have hrenewal := eventually_postKickMixedPopulationRenewalFactor_le_width_inv_two_fifths
    hgap
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hscale, hrenewal, hlog.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2 : ℕ)] with n hscaleN hrenewalN hlogone hn
  dsimp only at hscaleN hrenewalN ⊢
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith [hlogone]
  have hr : r ≠ 0 := by
    unfold r logarithmicHiddenRank
    exact Nat.ne_of_gt (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlogpos R))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hellpos : 0 < ell := by dsimp [ell]; linarith
  have hscale :
      3 * ell * (Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) +
        3 * Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) ^ ((2 : ℝ) / 5)) ≤
      (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    simpa only [r, ell, Real.rpow_one] using hscaleN
  have hrenewal : Real.exp (-((ell ^ lambda / (2 * ell ^ (2 * Ksh))) ^ 2 / 6)) / 2 ≤
      (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    simpa only [ell] using hrenewalN
  have hneg : (n : ℝ) ^ (-(2 : ℝ) / 5) =
      1 / (n : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [show -(2 : ℝ) / 5 = -((2 : ℝ) / 5) by ring,
      Real.rpow_neg hnreal.le, ← one_div]
  have hscaleInv : (n : ℝ) ^ (-(2 : ℝ) / 5) ≤
      1 / (n : ℝ) ^ ((2 : ℝ) / 5) := by rw [hneg]
  intro B A W H epsilon q z hnlarge hB hA hW hH hepsilon hepsilonScale hq
    hgrid hs hLambda hkick hold hz hresidual
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B A W H
    (ell ^ lambda)
  have hCalibration := postKickMixedAnalyticCurve_manuscriptCanonicalStep_calibration
    target K M n r hnlarge (expansion := ell ^ lambda) hB hA hW hH
  dsimp only [L, step] at hCalibration
  rcases hCalibration with ⟨hstep, hnewReach, holdReach⟩
  have hAmp := norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedNetScore
    target (show n ≠ 0 by omega) hr (show 0 < n - 1 by omega)
      hB hA hW hH hstep hepsilon hq hnewReach holdReach hz
      hs hLambda hkick hold
  have hAmpFactor :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
          (etaKick n r (ell ^ lambda)) z‖ ≤
        |etaKick n r (ell ^ lambda)| * (n : ℝ) *
          postKickMixedAnalyticCurveNetScheduleCorrectionFactorOnGrid
            target K M N₀ Dnet n r (n - 1) B A W H epsilon
              (ell ^ lambda) q (ell ^ lambda) (ell ^ Ksh) *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ := by
    simpa only [postKickMixedAnalyticCurveNetScheduleCorrectionFactorOnGrid,
      postKickMixedAnalyticCurveNetScheduleCorrectionFactor, d, L, step] using hAmp
  exact norm_initializationPostFirstKickOutputAmplitudeCorrection_le_n_inv_third_of_mixedNetScheduleFactor
    target K M N₀ Dnet hnlarge (by omega) hepsilonScale hgrid hscale hrenewal
      hAmpFactor hresidual

/-- The old-curve envelope route schedules the same `n^(-1/3)` amplitude
correction without imposing the incompatible `(n+1) * H` Gaussian-cap bound.
The envelope event and its calibrated shell comparison are explicit inputs;
their probability is charged by the separate envelope schedule. -/
theorem eventually_outputAmplitudeCorrection_le_n_inv_third_of_mixedNetScoreScale_and_envelope
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {R lambda Ksh : ℝ} (hR : 0 ≤ R) (hlambda : 0 ≤ lambda)
    (hgap : 1 / 2 < lambda - 2 * Ksh) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      ∀ (B A W H epsilon q : ℝ) (Nenv : ℕ)
        (nodeBound energyBound anchorBound : ℝ)
        (z : InitializationCoordinate n r → ℝ),
        2 ≤ n →
        0 ≤ B → 0 ≤ A → 0 ≤ W → 0 ≤ H →
        0 ≤ epsilon → epsilon ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) →
        0 ≤ q →
        (let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
         let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
         let step := postKickMixedAnalyticCurveCanonicalStep
           target n r L B A W H (ell ^ lambda)
         ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
             target n r d L B A W H step (ell ^ lambda) / 3) *
           (2 * postKickMixedAnalyticCurveCommonApproximationError
               target n r d B A W H step (ell ^ lambda) +
             postKickMixedAnalyticCurveCommonLipschitz
               target n r d L B A W H step (ell ^ lambda) *
                 (4 / ((n ^ 25 - 1 : ℕ) : ℝ))) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5)) →
        2 ≤ ell ^ Ksh →
        8 * (ell ^ Ksh) ^ 2 ≤ ell ^ lambda →
        ell ^ lambda / ell ^ Ksh ≤
          Real.sqrt ((r : ℝ) * (ell ^ lambda) ^ 2 * q) / Real.sqrt (r : ℝ) →
        z ∈ initializationPostKickMixedNetScoreGoodEvent target n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n ^ 25 - 1) B A W H
          (postKickMixedAnalyticCurveCanonicalStep target n r
            (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
            B A W H (ell ^ lambda)) epsilon (ell ^ lambda) q →
        0 < Nenv → 0 ≤ energyBound → 0 ≤ anchorBound → 0 ≤ nodeBound →
        z ∈ initializationInitialCurveEnvelopeGoodEvent
          n r Nenv nodeBound energyBound anchorBound →
        anchorBound + nodeBound +
          (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) *
            (1 / Nenv) ≤ ell ^ Ksh →
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤ 3 * ell →
        ‖initializationPostFirstKickOutputAmplitudeCorrection target
          (etaKick n r (ell ^ lambda)) z‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hscale := eventually_firstUpdateCorrection_sum_le_n_inv_third_of_logarithmicSchedule
    (R := R) (lambda := lambda) (d := 1) (C := 3)
      hR hlambda (by norm_num) (by norm_num)
  have hrenewal := eventually_postKickMixedPopulationRenewalFactor_le_width_inv_two_fifths
    hgap
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hscale, hrenewal, hlog.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2 : ℕ)] with n hscaleN hrenewalN hlogone hn
  dsimp only at hscaleN hrenewalN ⊢
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  have hlogpos : 0 < ell := by linarith [hlogone]
  have hr : r ≠ 0 := by
    unfold r logarithmicHiddenRank
    exact Nat.ne_of_gt (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlogpos R))
  have hscale' :
      3 * ell * (Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) +
        3 * Real.sqrt (r : ℝ) * ell ^ lambda / (n : ℝ) ^ ((2 : ℝ) / 5)) ≤
      (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    simpa only [r, ell, Real.rpow_one] using hscaleN
  have hrenewal' : Real.exp (-((ell ^ lambda / (2 * ell ^ (2 * Ksh))) ^ 2 / 6)) / 2 ≤
      (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    simpa only [ell] using hrenewalN
  intro B A W H epsilon q Nenv nodeBound energyBound anchorBound z hnlarge
    hB hA hW hH hepsilon hepsilonScale hq hgrid hs hLambda hkick hz
    hNenv henergy hanchor hnode hzEnvelope hEnvelopeScale hresidual
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B A W H
    (ell ^ lambda)
  have hCalibration := postKickMixedAnalyticCurve_manuscriptCanonicalStep_calibration
    target K M n r hnlarge (expansion := ell ^ lambda) hB hA hW hH
  dsimp only [L, step] at hCalibration
  rcases hCalibration with ⟨hstep, hnewReach, holdReach⟩
  rcases hz with ⟨hnet, hscore⟩
  have hAmp :=
    norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet_and_envelope
      target (show n ≠ 0 by omega) hr (show 0 < n ^ 25 - 1 by
        have : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
        omega)
      hB hA hW hH hstep hepsilon hq hnewReach holdReach hnet hNenv
      henergy hanchor hnode hzEnvelope hEnvelopeScale hscore hs hLambda hkick
  have hAmpFactor :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
          (etaKick n r (ell ^ lambda)) z‖ ≤
        |etaKick n r (ell ^ lambda)| * (n : ℝ) *
          postKickMixedAnalyticCurveNetScheduleCorrectionFactorOnGrid
            target K M N₀ Dnet n r (n ^ 25 - 1) B A W H epsilon
              (ell ^ lambda) q (ell ^ lambda) (ell ^ Ksh) *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ := by
    simpa only [postKickMixedAnalyticCurveNetScheduleCorrectionFactorOnGrid,
      d, L, step] using hAmp
  exact norm_initializationPostFirstKickOutputAmplitudeCorrection_le_n_inv_third_of_mixedNetScheduleFactor
    target K M N₀ Dnet hnlarge (show 0 < n ^ 25 - 1 by
      have : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
      omega) hepsilonScale hgrid hscale' hrenewal'
      hAmpFactor hresidual

/-- The two first-update correction scales fit the manuscript's inverse-log
entry tolerance. This is the scalar calibration needed after the bias and
mixed-net amplitude events have each supplied their `n^(-1/3)` bounds. -/
theorem eventually_two_width_inv_third_le_sqrt_logarithmicTailTolerance_div_96
    {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        Real.sqrt (logarithmicTailTolerance n D) / 96 := by
  let p : ℝ := D / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hsmall :=
    ((isLittleO_log_rpow_rpow_atTop p
      (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left (192 : ℝ)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop,
      192 * (Real.log (n : ℝ)) ^ p ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    filter_upwards [hsmall.eventuallyLE,
      hlog.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (2 : ℕ)] with n hsmallN hlogN hn
    have hleft : 0 ≤ 192 * (Real.log (n : ℝ)) ^ p := by
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
    have hright : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg hleft, abs_of_nonneg hright] using hsmallN
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ)] with n hlarge hn
  let ell : ℝ := Real.log (n : ℝ)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hell : 0 < ell := by
    dsimp [ell]
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogPowSq : (ell ^ p) ^ 2 = ell ^ D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hell.le]
    congr 1
    dsimp [p]
    ring
  have hnPowSq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 =
      (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnreal.le]
    congr 1
    ring
  have hlargeN : 192 * ell ^ p ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    simpa only [ell] using hlarge
  have hlargeSq : 36864 * ell ^ D ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hsquare := (sq_le_sq₀ (by positivity) (by positivity)).2 hlargeN
    calc
      36864 * ell ^ D = (192 * ell ^ p) ^ 2 := by
        rw [mul_pow, hlogPowSq]
        norm_num
      _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := hsquare
      _ = (n : ℝ) ^ (2 / 3 : ℝ) := hnPowSq
  have hcancel : ell ^ D * ell ^ (-D) = 1 := by
    rw [← Real.rpow_add hell]
    simp
  have hlargeProduct : 36864 ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ell ^ (-D) := by
    calc
      36864 = (36864 * ell ^ D) * ell ^ (-D) := by
        rw [mul_assoc, hcancel, mul_one]
      _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ell ^ (-D) :=
        mul_le_mul_of_nonneg_right hlargeSq (Real.rpow_nonneg hell.le _)
  have hnInv : (n : ℝ) ^ (-(1 : ℝ) / 3) =
      ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring,
      Real.rpow_neg hnreal.le]
  have hleftSq : (2 * (n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 =
      4 / (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      (2 * (n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 =
          4 * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)⁻¹ := by
        rw [hnInv, mul_pow, inv_pow]
        ring
      _ = 4 / (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [hnPowSq]
        exact (div_eq_mul_inv (4 : ℝ) ((n : ℝ) ^ (2 / 3 : ℝ))).symm
  have hrightSq : (Real.sqrt (logarithmicTailTolerance n D) / 96) ^ 2 =
      ell ^ (-D) / 9216 := by
    rw [show logarithmicTailTolerance n D = ell ^ (-D) by rfl, div_pow,
      Real.sq_sqrt (Real.rpow_nonneg hell.le _)]
    norm_num
  have hmiddle : 4 / (n : ℝ) ^ (2 / 3 : ℝ) ≤ ell ^ (-D) / 9216 := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hnreal _)).2
    calc
      4 ≤ (ell ^ (-D) * (n : ℝ) ^ (2 / 3 : ℝ)) / 9216 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 9216)).2
        nlinarith [hlargeProduct]
      _ = (ell ^ (-D) / 9216) * (n : ℝ) ^ (2 / 3 : ℝ) := by ring
  have hsq :
      (2 * (n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 ≤
        (Real.sqrt (logarithmicTailTolerance n D) / 96) ^ 2 := by
    rw [hleftSq, hrightSq]
    exact hmiddle
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  exact hsq

/-- Once the bias and amplitude corrections have their scheduled
`n^(-1/3)` bounds, their sum meets the selected smooth-filter component
budget. The two pointwise bounds are supplied by the residual-cap and
mixed-net-score events, respectively. -/
theorem eventually_norm_outputCorrection_sum_le_sqrt_logarithmicTailTolerance_div_96
    {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (target : RealTrigPolynomial) {r : ℕ}
        (z : InitializationCoordinate n r → ℝ) (eta : ℝ),
        ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ ≤
            (n : ℝ) ^ (-(1 : ℝ) / 3) →
        ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ≤
            (n : ℝ) ^ (-(1 : ℝ) / 3) →
        ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ +
            ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ≤
          Real.sqrt (logarithmicTailTolerance n D) / 96 := by
  filter_upwards [
    eventually_two_width_inv_third_le_sqrt_logarithmicTailTolerance_div_96 hD]
    with n hscale
  intro target r z eta hbias hamp
  calc
    _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) +
        (n : ℝ) ^ (-(1 : ℝ) / 3) := add_le_add hbias hamp
    _ = 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by ring
    _ ≤ Real.sqrt (logarithmicTailTolerance n D) / 96 := hscale

/-- Pointwise form consumed by the absolute-component capture constructor. -/
theorem norm_outputCorrection_sum_le_sqrtEpsilon_div_96_of_n_inv_third
    {n r : ℕ} (target : RealTrigPolynomial) (eta eps : ℝ)
    (hscale : 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ Real.sqrt eps / 96)
    (z : InitializationCoordinate n r → ℝ)
    (hbias : ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ ≤
      (n : ℝ) ^ (-(1 : ℝ) / 3))
    (hamplitude : ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ≤
      (n : ℝ) ^ (-(1 : ℝ) / 3)) :
    ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ +
        ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ≤
      Real.sqrt eps / 96 := by
  calc
    _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) + (n : ℝ) ^ (-(1 : ℝ) / 3) :=
      add_le_add hbias hamplitude
    _ = 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by ring
    _ ≤ Real.sqrt eps / 96 := hscale

/-- The residual-cap and mixed-net-score events supply both correction
bounds on their intersection. Thus the small-update part of the absolute
entry component is established pointwise, with its event memberships explicit.
-/
theorem eventually_outputCorrection_sum_le_sqrtTailTolerance_of_commonEvents
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    (htarget : ‖target.evalL2‖ ≤ 1)
    {R D lambda Ksh : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hlambda : 0 ≤ lambda)
    (hgap : 1 / 2 < lambda - 2 * Ksh) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let residualCap := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
          Real.sqrt (2 * (D + 3) * Real.log ell + 2)
      ∀ (B A W H epsilon q : ℝ)
        (z : InitializationCoordinate n r → ℝ),
        2 ≤ n →
        0 ≤ B → 0 ≤ A → 0 ≤ W → 0 ≤ H →
        0 ≤ epsilon → epsilon ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) →
        0 ≤ q →
        (let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
         let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
         let step := postKickMixedAnalyticCurveCanonicalStep
           target n r L B A W H (ell ^ lambda)
         ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
             target n r d L B A W H step (ell ^ lambda) / 3) *
           (2 * postKickMixedAnalyticCurveCommonApproximationError
               target n r d B A W H step (ell ^ lambda) +
             postKickMixedAnalyticCurveCommonLipschitz
               target n r d L B A W H step (ell ^ lambda) *
                 (4 / ((n - 1 : ℕ) : ℝ))) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5)) →
        2 ≤ ell ^ Ksh →
        8 * (ell ^ Ksh) ^ 2 ≤ ell ^ lambda →
        ell ^ lambda / ell ^ Ksh ≤
          Real.sqrt ((r : ℝ) * (ell ^ lambda) ^ 2 * q) / Real.sqrt (r : ℝ) →
        Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
            Real.sqrt (r : ℝ) ≤ ell ^ Ksh →
        z ∈ initializationExactResidualL2CapEvent n r target residualCap →
        z ∈ initializationPostKickMixedNetScoreGoodEvent target n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) B A W H
          (postKickMixedAnalyticCurveCanonicalStep target n r
            (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
            B A W H (ell ^ lambda)) epsilon (ell ^ lambda) q →
        ‖initializationPostFirstKickOutputBiasCorrection target
            (etaKick n r (ell ^ lambda)) z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target
            (etaKick n r (ell ^ lambda)) z‖ ≤
          Real.sqrt (logarithmicTailTolerance n D) / 96 := by
  have hresidual := eventually_initializationExactResidualL2CapEvent_norm_le_threeLog
    (R := R) (D := D) hR (le_of_lt hD) target htarget
  have hbias := eventually_outputBiasCorrection_le_n_inv_third_of_initialResidualCap
    (R := R) (D := D) (lambda := lambda) hR (le_of_lt hD) hlambda target htarget
  have hamp := eventually_outputAmplitudeCorrection_le_n_inv_third_of_mixedNetScoreScale
    target K M N₀ Dnet hR hlambda hgap
  have hscale :=
    eventually_two_width_inv_third_le_sqrt_logarithmicTailTolerance_div_96 hD
  filter_upwards [hresidual, hbias, hamp, hscale] with n hresidual hbias hamp hscale
  dsimp only at hresidual hbias hamp ⊢
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let residualCap := fullEntryGaussianTrainableThreshold n r
      (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
      Real.sqrt (2 * (D + 3) * Real.log ell + 2)
  intro B A W H epsilon q z hn hB hA hW hH hepsilon hepsilonScale hq
    hgrid hs hLambda hkick hold hResidualCap hMixedScore
  have hresidualBound :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ 3 * ell := hresidual z hResidualCap
  have hbiasBound :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r (ell ^ lambda)) z‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) :=
    hbias z hResidualCap
  have hampBound :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r (ell ^ lambda)) z‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) :=
    hamp B A W H epsilon q z hn hB hA hW hH hepsilon hepsilonScale hq
      hgrid hs hLambda hkick hold hMixedScore hresidualBound
  exact norm_outputCorrection_sum_le_sqrtEpsilon_div_96_of_n_inv_third
    target (etaKick n r (ell ^ lambda)) (logarithmicTailTolerance n D)
    hscale z hbiasBound hampBound

/-- The combined first-update correction uses the envelope-based amplitude
route, so it needs no full-entry Gaussian-cap bound on the old curve. -/
theorem eventually_outputCorrection_sum_le_sqrtTailTolerance_of_commonEvents_and_envelope
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    (htarget : ‖target.evalL2‖ ≤ 1)
    {R D lambda : ℝ} (hR : 0 < R) (hD : 0 < D)
    (hlambda : 0 ≤ lambda)
    (hgap : 1 / 2 < lambda - 2 * (D / 3 + 3 / 4)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let residualCap := fullEntryGaussianTrainableThreshold n r
          (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
          Real.sqrt (2 * (D + 3) * Real.log ell + 2)
      ∀ (B A W H epsilon q : ℝ) (Nenv : ℕ)
        (nodeBound energyBound anchorBound : ℝ)
        (z : InitializationCoordinate n r → ℝ),
        2 ≤ n →
        0 ≤ B → 0 ≤ A → 0 ≤ W → 0 ≤ H →
        0 ≤ epsilon → epsilon ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) →
        0 ≤ q →
        (let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
         let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
         let step := postKickMixedAnalyticCurveCanonicalStep
           target n r L B A W H (ell ^ lambda)
         ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
             target n r d L B A W H step (ell ^ lambda) / 3) *
           (2 * postKickMixedAnalyticCurveCommonApproximationError
               target n r d B A W H step (ell ^ lambda) +
             postKickMixedAnalyticCurveCommonLipschitz
               target n r d L B A W H step (ell ^ lambda) *
                 (4 / ((n ^ 25 - 1 : ℕ) : ℝ))) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5)) →
        2 ≤ ell ^ (D / 3 + 3 / 4) →
        8 * (ell ^ (D / 3 + 3 / 4)) ^ 2 ≤ ell ^ lambda →
        ell ^ lambda / ell ^ (D / 3 + 3 / 4) ≤
          Real.sqrt ((r : ℝ) * (ell ^ lambda) ^ 2 * q) / Real.sqrt (r : ℝ) →
        z ∈ initializationExactResidualL2CapEvent n r target residualCap →
        z ∈ initializationPostKickMixedNetScoreGoodEvent target n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n ^ 25 - 1) B A W H
          (postKickMixedAnalyticCurveCanonicalStep target n r
            (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
            B A W H (ell ^ lambda)) epsilon (ell ^ lambda) q →
        0 < Nenv → 0 ≤ energyBound → 0 ≤ anchorBound → 0 ≤ nodeBound →
        z ∈ initializationInitialCurveEnvelopeGoodEvent
          n r Nenv nodeBound energyBound anchorBound →
        anchorBound + nodeBound +
          (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) *
            (1 / Nenv) ≤ ell ^ (D / 3 + 3 / 4) →
        ‖initializationPostFirstKickOutputBiasCorrection target
            (etaKick n r (ell ^ lambda)) z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target
            (etaKick n r (ell ^ lambda)) z‖ ≤
          Real.sqrt (logarithmicTailTolerance n D) / 96 := by
  have hresidual := eventually_initializationExactResidualL2CapEvent_norm_le_threeLog
    (R := R) (D := D) hR.le hD.le target htarget
  have hbias := eventually_outputBiasCorrection_le_n_inv_third_of_initialResidualCap
    (R := R) (D := D) (lambda := lambda) hR.le hD.le hlambda target htarget
  have hamp :=
    eventually_outputAmplitudeCorrection_le_n_inv_third_of_mixedNetScoreScale_and_envelope
      target K M N₀ Dnet hR.le hlambda hgap
  have hscale :=
    eventually_two_width_inv_third_le_sqrt_logarithmicTailTolerance_div_96 hD
  filter_upwards [hresidual, hbias, hamp, hscale] with n hresidual hbias hamp hscale
  dsimp only at hresidual hbias hamp ⊢
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let residualCap := fullEntryGaussianTrainableThreshold n r
      (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
      Real.sqrt (2 * (D + 3) * Real.log ell + 2)
  intro B A W H epsilon q Nenv nodeBound energyBound anchorBound z hn hB hA hW hH
    hepsilon hepsilonScale hq hgrid hKsh hLambda hkick hResidualCap hMixedScore
    hNenv henergy hanchor hnode hzEnvelope hEnvelopeScale
  have hresidualBound :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ 3 * ell := hresidual z hResidualCap
  have hbiasBound :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r (ell ^ lambda)) z‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) :=
    hbias z hResidualCap
  have hampBound :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r (ell ^ lambda)) z‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) :=
    hamp B A W H epsilon q Nenv nodeBound energyBound anchorBound z hn hB hA hW hH
      hepsilon hepsilonScale hq hgrid
      hKsh hLambda
      (by simpa only [Real.rpow_one] using hkick)
      hMixedScore hNenv henergy hanchor hnode hzEnvelope hEnvelopeScale hresidualBound
  exact norm_outputCorrection_sum_le_sqrtEpsilon_div_96_of_n_inv_third
    target (etaKick n r (ell ^ lambda)) (logarithmicTailTolerance n D)
    hscale z hbiasBound hampBound

/-- The residual-cap and mixed-net/score failure charges compose for the
common event used by the correction estimate. Existing Gaussian, analytic-net,
and point-score tails remain explicit inputs; no independence is used. -/
theorem measureReal_residualCap_inter_mixedNetScore_compl_le
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon expansion q residualCap residualFailure scoreFailure : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon)
    (hresidual :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationExactResidualL2CapEvent n r target residualCap)ᶜ ≤ residualFailure)
    (hscore :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedPointScoreGoodEvent target n r q)ᶜ ≤ scoreFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationExactResidualL2CapEvent n r target residualCap ∩
        initializationPostKickMixedNetScoreGoodEvent target n r d L N
          B A W H step epsilon expansion q)ᶜ ≤
        residualFailure + (fullEntryGaussianFailureBudget n r B A W H +
          postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon + scoreFailure) := by
  have hscoreNet := measureReal_initializationPostKickMixedNetScoreGoodEvent_compl_le_explicit
    (target := target) (n := n) (r := r) (d := d) (L := L) (N := N)
    (B := B) (A := A) (W := W) (H := H) (step := step) (epsilon := epsilon)
    (expansion := expansion) (q := q) (scoreFailure := scoreFailure)
    hn hr hN hB hA hW hH hepsilon hscore
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add hresidual hscoreNet)

#print axioms
  norm_initializationPostFirstKickOutputAmplitudeCorrection_le_n_inv_third_of_mixedNetScheduleFactor
#print axioms
  eventually_outputAmplitudeCorrection_le_n_inv_third_of_mixedNetScoreScale_and_envelope

end

end MMNNTrain
