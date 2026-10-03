import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetCoreCanonicalBudget
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.Initialization.Trajectory.InitializationSelectedStoppedRateControls
import MMNNTrain.Dynamics.Descent.CandidateRadiusBudget
import MMNNTrain.Dynamics.Schedules.ManuscriptExponentSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Selected dynamics scalars at logarithmic rank

The canonical first-kick curvature estimate has a simple obstruction at the
manuscript kick scale.  For the viable post-entry scalar, the selected step
exponent converts an explicit polylogarithmic curvature envelope into the
required eventual stability inequality.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The canonical candidate curvature cap always contains its bare
`4 * (n + 1)` contribution. -/
theorem four_mul_succ_le_fullEntryCandidateCurvatureCap
    (target : RealTrigPolynomial) (n r : ℕ) (B A W eta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (heta : 0 ≤ eta) :
    4 * ((n : ℝ) + 1) ≤ fullEntryCandidateCurvatureCap target n r B A W eta := by
  have hbase : 0 ≤ fullEntryBaseResidualCap target n B A := by
    dsimp only [fullEntryBaseResidualCap]
    exact add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hA))
      target.coefficientSum_nonneg
  have houtput : 0 ≤ fullEntryCandidateOutputAmplitudeCap target n B A eta := by
    dsimp only [fullEntryCandidateOutputAmplitudeCap]
    exact add_nonneg hA (mul_nonneg heta hbase)
  have hresidual : 0 ≤ fullEntryCandidateResidualCap target n r B A W eta := by
    dsimp only [fullEntryCandidateResidualCap]
    exact add_nonneg hbase (mul_nonneg heta (Real.sqrt_nonneg _))
  unfold fullEntryCandidateCurvatureCap populationLossLineUniformCurvatureQuadraticConstant
  have hsquare : 0 ≤
      2 * ((n : ℝ) * fullEntryCandidateOutputAmplitudeCap target n B A eta *
        Real.sqrt (((n : ℝ) + 1) * ((r : ℝ) * W ^ 2))) ^ 2 := by positivity
  have hlast : 0 ≤
      fullEntryCandidateResidualCap target n r B A W eta * (n : ℝ) *
        (2 * Real.sqrt (((n : ℝ) + 1) * ((r : ℝ) * W ^ 2)) +
          fullEntryCandidateOutputAmplitudeCap target n B A eta *
            Real.sqrt (((n : ℝ) + 1) * ((r : ℝ) * W ^ 2)) ^ 2) := by
    exact mul_nonneg (mul_nonneg hresidual (Nat.cast_nonneg _))
      (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg houtput (sq_nonneg _)))
  linarith

/-- Consequently, for positive width and rank, a fixed expansion above
`1/4` makes the canonical first-kick scalar strictly larger than one.  Thus
that scalar cannot be discharged by a large-width argument at such an
expansion. -/
theorem one_lt_etaKick_mul_fullEntryCandidateCurvatureCap_of_quarter_lt_expansion
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (B A W expansion : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (_hW : 0 ≤ W)
    (hexpansion : 1 / 4 < expansion) :
    1 < etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  have heta : 0 < etaKick n r expansion :=
    etaKick_pos hnpos hrpos (by linarith)
  have hcap := four_mul_succ_le_fullEntryCandidateCurvatureCap
    target n r B A W (etaKick n r expansion) hB hA heta.le
  have hsqrt : 1 ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hrpos)
  have hkickle : 4 * expansion ≤ etaKick n r expansion * (4 * ((n : ℝ) + 1)) := by
    unfold etaKick
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have hsqrtExpansion : expansion ≤ Real.sqrt (r : ℝ) * expansion := by
      nlinarith
    have heq :
        (Real.sqrt (r : ℝ) * expansion / (n : ℝ)) * (4 * ((n : ℝ) + 1)) =
          4 * (Real.sqrt (r : ℝ) * expansion) * (1 + 1 / (n : ℝ)) := by
      field_simp
    rw [heq]
    calc
      4 * expansion ≤ 4 * (Real.sqrt (r : ℝ) * expansion) := by nlinarith
      _ ≤ 4 * (Real.sqrt (r : ℝ) * expansion) * (1 + 1 / (n : ℝ)) := by
        exact le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  have hscaled := mul_le_mul_of_nonneg_left hcap heta.le
  nlinarith

/-- An `n * log(n)^(2 Kanc)` upper envelope for any nonnegative curvature
sequence is sufficient for the selected post-entry step exponent to make the
twice-curvature product eventually at most one. -/
theorem eventually_selected_postEntryCurvature_stable_of_envelope
    (Kanc deltaExp : ℝ) (hdelta : 0 < deltaExp)
    (curvature : ℕ → ℝ)
    (henvelope : ∀ᶠ n : ℕ in atTop,
      curvature n ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ (2 * Kanc)) :
    ∀ᶠ n : ℕ in atTop,
      2 * etaInfinity n (selectedStepExponent Kanc deltaExp) * curvature n ≤ 1 := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ deltaExp) atTop atTop :=
    (tendsto_rpow_atTop hdelta).comp hlog
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ (Real.log (n : ℝ)) ^ deltaExp :=
    hpow.eventually (eventually_ge_atTop 2)
  filter_upwards [henvelope, hlarge, eventually_gt_atTop (1 : ℕ)] with n henv hlarge hn
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hstep : selectedStepExponent Kanc deltaExp = 2 * Kanc + deltaExp := rfl
  have hselected :
      2 * etaInfinity n (selectedStepExponent Kanc deltaExp) *
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (2 * Kanc)) =
        2 / (Real.log (n : ℝ)) ^ deltaExp := by
    rw [hstep]
    unfold etaInfinity
    rw [Real.rpow_add hlogpos]
    field_simp [ne_of_gt hnreal, ne_of_gt (Real.rpow_pos_of_pos hlogpos (2 * Kanc)),
      ne_of_gt (Real.rpow_pos_of_pos hlogpos deltaExp)]
  calc
    2 * etaInfinity n (selectedStepExponent Kanc deltaExp) * curvature n ≤
        2 * etaInfinity n (selectedStepExponent Kanc deltaExp) *
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (2 * Kanc)) := by
      exact mul_le_mul_of_nonneg_left henv (by
        exact mul_nonneg (by norm_num) (etaInfinity_pos hn).le)
    _ = 2 / (Real.log (n : ℝ)) ^ deltaExp := hselected
    _ ≤ 1 := (div_le_one₀ (by positivity)).2 hlarge

/-- Shared Gaussian quantiles and logarithmic hidden rank require no change
to the selected-exponent argument: it remains only to establish the displayed
explicit curvature envelope for those concrete thresholds. -/
theorem eventually_sharedQuantile_logarithmicRank_postEntryCurvature_stable
    (target : RealTrigPolynomial) (R Kanc deltaExp zeta expansion : ℝ)
    (_hKanc : 0 ≤ Kanc) (hdelta : 0 < deltaExp) (rho : ℕ → ℝ)
    (henvelope : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n zeta
      let T := fullEntryGaussianTrainableThreshold n r q
      let O := fullEntryGaussianOuterThreshold n r q
      populationLossLineUniformCurvatureQuadraticConstant n
          (T + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n) +
            (n : ℝ) * (T +
              (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n)) +
            target.coefficientSum)
          (T + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n))
          ((r : ℝ) * O ^ 2) ≤
        (n : ℝ) * (Real.log (n : ℝ)) ^ (2 * Kanc)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n zeta
      let T := fullEntryGaussianTrainableThreshold n r q
      let O := fullEntryGaussianOuterThreshold n r q
      2 * etaInfinity n (selectedStepExponent Kanc deltaExp) *
        populationLossLineUniformCurvatureQuadraticConstant n
          (T + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n) +
            (n : ℝ) * (T +
              (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n)) +
            target.coefficientSum)
          (T + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n))
          ((r : ℝ) * O ^ 2) ≤ 1 := by
  let curvature : ℕ → ℝ := fun n ↦
    let r := logarithmicHiddenRank R n
    let q := logarithmicTailTolerance n zeta
    let T := fullEntryGaussianTrainableThreshold n r q
    let O := fullEntryGaussianOuterThreshold n r q
    populationLossLineUniformCurvatureQuadraticConstant n
      (T + (etaKick n r expansion *
          Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n) +
        (n : ℝ) * (T +
          (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n)) +
        target.coefficientSum)
      (T + (etaKick n r expansion *
        Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n))
      ((r : ℝ) * O ^ 2)
  simpa only [curvature] using
    eventually_selected_postEntryCurvature_stable_of_envelope
      Kanc deltaExp hdelta curvature henvelope

/-- A fixed power of `log log n` is eventually dominated by any positive
power of `log n`.  This is the only asymptotic comparison needed to turn the
four displayed tests in `lem: final scalar check` into scalar exponent tests. -/
private theorem eventually_logLog_rpow_le_log_rpow
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop,
      (Real.log (Real.log (n : ℝ))) ^ p ≤ (Real.log (n : ℝ)) ^ q := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub :=
    (isLittleO_log_rpow_atTop (by positivity : 0 < q / (2 * p))).comp_tendsto hlog
  filter_upwards [hsub.eventuallyLE, hlog.eventually (eventually_ge_atTop (2 : ℝ))]
    with n hsub hlarge
  have hell : 1 < Real.log (n : ℝ) := by linarith
  have hloglog : 0 < Real.log (Real.log (n : ℝ)) :=
    Real.log_pos hell
  have hbase : Real.log (Real.log (n : ℝ)) ≤
      (Real.log (n : ℝ)) ^ (q / (2 * p)) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos hloglog,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < Real.log (n : ℝ)) _)] using hsub
  have hpowsmall := Real.rpow_le_rpow hloglog.le hbase hp.le
  have hpower : ((Real.log (n : ℝ)) ^ (q / (2 * p))) ^ p =
      (Real.log (n : ℝ)) ^ (q / 2) := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ Real.log (n : ℝ))]
    congr 1
    field_simp
  have hlast : (Real.log (n : ℝ)) ^ (q / 2) ≤
      (Real.log (n : ℝ)) ^ q :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log (n : ℝ))
      (by linarith)
  exact (hpowsmall.trans_eq hpower).trans hlast

set_option maxHeartbeats 1000000 in
/-- The four post-entry tests in `lem: final scalar check` follow from the
selected exponents once the sharp regularity envelopes from Step 3 are
available.  The envelope assumptions are kept explicit: this theorem proves
the scalar schedule implication, not the preceding analytic estimates for
`J`, `Hf`, or `H_L`. -/
theorem eventually_selected_postEntry_final_scalar_step_tests_of_envelopes
    {zeta Keff Ktgt Ksh deltaExp energyCap CJ CHf CHL : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp)
    (henergyCap : 0 < energyCap) (hCJ : 0 < CJ)
    (hCHf : 0 < CHf) (hCHL : 0 < CHL)
    (J Hf HL : ℕ → ℝ)
    (hJ : ∀ᶠ n : ℕ in atTop,
      let Kanc := selectedAnchorExponent
        (selectedLambdaExponent zeta Ktgt Ksh deltaExp)
      let ell := Real.log (n : ℝ)
      let h := Real.log ell
      0 ≤ J n ∧ J n ≤ CJ * Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h)
    (hHf : ∀ᶠ n : ℕ in atTop,
      0 ≤ Hf n ∧ Hf n ≤ CHf * (n : ℝ))
    (hHL : ∀ᶠ n : ℕ in atTop,
      let Kanc := selectedAnchorExponent
        (selectedLambdaExponent zeta Ktgt Ksh deltaExp)
      let ell := Real.log (n : ℝ)
      let h := Real.log ell
      0 ≤ HL n ∧ HL n ≤ CHL * (n : ℝ) * ell ^ (2 * Kanc) * h) :
    ∀ᶠ n : ℕ in atTop,
      let Q := selectedQExponent zeta Keff deltaExp
      let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
      let Kanc := selectedAnchorExponent lambda
      let Mη := selectedStepExponent Kanc deltaExp
      let ell := Real.log (n : ℝ)
      let epsilon := logarithmicTailTolerance n zeta
      let nmu := (n : ℝ) * ell ^ (-(Q + lambda))
      ∀ E, epsilon ≤ E → E ≤ energyCap →
        2 * etaInfinity n Mη * HL n ≤ 1 ∧
        2 * etaInfinity n Mη * J n ^ 2 ≤ 1 ∧
        2 * etaInfinity n Mη * E * Hf n ≤ Real.sqrt epsilon / 32 ∧
        4 * etaInfinity n Mη * Real.sqrt E * J n ≤
          paperStoppedRadius E epsilon nmu / 10 := by
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
  let Kanc := selectedAnchorExponent lambda
  let Mη := selectedStepExponent Kanc deltaExp
  have hQ : 0 < Q := by
    dsimp [Q]
    exact selectedQExponent_pos hzeta.le hKeff hdelta
  have hlambda : zeta < lambda := by
    dsimp [lambda]
    exact lt_of_lt_of_le (by linarith : zeta < zeta + Ktgt + deltaExp)
      (le_max_left _ _)
  have hKanc : lambda ≤ Kanc := le_max_right _ _
  have hKancPos : 0 < Kanc := by linarith
  have hMη : Mη = 2 * Kanc + deltaExp := by
    rfl
  have hMminusZeta : 0 < Mη - zeta / 2 := by
    rw [hMη]
    linarith
  let candidateExponent : ℝ := Mη - Kanc + (Q + lambda - zeta) / 2
  have hCandidateExponent : 0 < candidateExponent := by
    dsimp only [candidateExponent]
    rw [hMη]
    linarith
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogsquare : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ)) ^ (1 : ℝ) ≤
        (Real.log (n : ℝ)) ^ (deltaExp / 2) :=
    eventually_logLog_rpow_le_log_rpow (by norm_num) (by positivity)
  have hlogsqrt : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (Real.log (Real.log (n : ℝ))) ≤
        (Real.log (n : ℝ)) ^ (candidateExponent / 2) := by
    have h := eventually_logLog_rpow_le_log_rpow
      (p := (1 : ℝ) / 2) (q := candidateExponent / 2) (by norm_num)
      (by positivity)
    filter_upwards [h, hlog.eventually (eventually_ge_atTop (3 : ℝ))]
      with n hh hn
    have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := by
      exact Real.log_nonneg (by linarith)
    simpa only [Real.sqrt_eq_rpow] using hh
  have hdeltaGrow : ∀ᶠ n : ℕ in atTop,
      2 * CHL ≤ (Real.log (n : ℝ)) ^ (deltaExp / 2) := by
    have hpow : Tendsto
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (deltaExp / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp hlog
    exact hpow.eventually (eventually_ge_atTop (2 * CHL))
  have hJgrow : ∀ᶠ n : ℕ in atTop,
      2 * CJ ^ 2 ≤ (Real.log (n : ℝ)) ^ (deltaExp / 2) := by
    have hpow : Tendsto
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (deltaExp / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp hlog
    exact hpow.eventually (eventually_ge_atTop (2 * CJ ^ 2))
  have hTaylorGrow : ∀ᶠ n : ℕ in atTop,
      64 * CHf * energyCap ≤ (Real.log (n : ℝ)) ^ (Mη - zeta / 2) := by
    have hpow : Tendsto
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (Mη - zeta / 2)) atTop atTop :=
      (tendsto_rpow_atTop hMminusZeta).comp hlog
    exact hpow.eventually (eventually_ge_atTop (64 * CHf * energyCap))
  have hCandidateGrow : ∀ᶠ n : ℕ in atTop,
      (10 * CJ * Real.sqrt energyCap) / Real.sqrt (2 * Real.log 2) ≤
      (Real.log (n : ℝ)) ^ (candidateExponent / 2) := by
    have hpow : Tendsto
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (candidateExponent / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp hlog
    exact hpow.eventually (eventually_ge_atTop
      ((10 * CJ * Real.sqrt energyCap) / Real.sqrt (2 * Real.log 2)))
  filter_upwards [hJ, hHf, hHL, hlogsquare, hlogsqrt, hdeltaGrow,
    hJgrow, hTaylorGrow, hCandidateGrow, hlog.eventually
      (eventually_ge_atTop (3 : ℝ)), eventually_gt_atTop (2 : ℕ)]
    with n hJn hHfn hHLn hlogsquare hlogsqrt hdeltaGrow hJgrow
      hTaylorGrow hCandidateGrow hlarge hn
  let ell := Real.log (n : ℝ)
  let h := Real.log ell
  let epsilon := logarithmicTailTolerance n zeta
  let nmu := (n : ℝ) * ell ^ (-(Q + lambda))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hell : 1 < ell := by linarith
  have hepsilonPos : 0 < epsilon := logarithmicTailTolerance_pos (by omega) zeta
  have hepsilonEq : epsilon = ell ^ (-zeta) := by rfl
  have hnmuPos : 0 < nmu := by
    dsimp only [nmu]
    exact mul_pos hnreal (Real.rpow_pos_of_pos (by linarith) _)
  have hratePos : 0 < etaInfinity n Mη := etaInfinity_pos (by omega)
  have hrateEq : etaInfinity n Mη = 1 / ((n : ℝ) * ell ^ Mη) := by
    rfl
  have hJbound : 0 ≤ J n ∧
      J n ≤ CJ * Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h := by
    simpa only [Kanc, ell, h] using hJn
  have hHfbound : 0 ≤ Hf n ∧ Hf n ≤ CHf * (n : ℝ) := hHfn
  have hHLbound : 0 ≤ HL n ∧
      HL n ≤ CHL * (n : ℝ) * ell ^ (2 * Kanc) * h := by
    simpa only [Kanc, ell, h] using hHLn
  have hstepone : 2 * etaInfinity n Mη * HL n ≤ 1 := by
    rw [hrateEq, hMη]
    have hcancel :
        2 * (1 / ((n : ℝ) * ell ^ (2 * Kanc + deltaExp))) *
            (CHL * (n : ℝ) * ell ^ (2 * Kanc) * h) =
          2 * CHL * h / ell ^ deltaExp := by
      have hnne : (n : ℝ) ≠ 0 := hnreal.ne'
      have hellne : ell ^ (2 * Kanc) ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith) _).ne'
      have hdelne : ell ^ deltaExp ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith) _).ne'
      rw [Real.rpow_add (by linarith : 0 < ell)]
      field_simp [hnne, hellne, hdelne]
      <;> ring
    calc
      _ ≤ 2 * etaInfinity n Mη * (CHL * (n : ℝ) * ell ^ (2 * Kanc) * h) :=
        mul_le_mul_of_nonneg_left hHLbound.2 (by positivity)
      _ = 2 * CHL * h / ell ^ deltaExp := hcancel
      _ ≤ 2 * CHL * ell ^ (deltaExp / 2) / ell ^ deltaExp := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          mul_le_mul_of_nonneg_left hlogsquare (by positivity : 0 ≤ 2 * CHL)
      _ ≤ 1 := by
        have hpowpos : 0 < ell ^ (deltaExp / 2) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hfactor : ell ^ deltaExp = ell ^ (deltaExp / 2) * ell ^ (deltaExp / 2) := by
          rw [← Real.rpow_add (by linarith : 0 < ell)]
          congr 1
          ring
        rw [hfactor]
        exact (div_le_one₀ (mul_pos hpowpos hpowpos)).2
          (mul_le_mul_of_nonneg_right hdeltaGrow hpowpos.le)
  have hsteptwo : 2 * etaInfinity n Mη * J n ^ 2 ≤ 1 := by
    rw [hrateEq, hMη]
    have hJsq : J n ^ 2 ≤ CJ ^ 2 * (n : ℝ) * ell ^ (2 * Kanc) * h := by
      have hsquare := (sq_le_sq₀ hJbound.1 (by positivity)).2 hJbound.2
      have hhpos : 0 < h := by
        dsimp only [h]
        exact Real.log_pos hell
      have hsqrtSq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hhpos.le
      have hpowerSq : (ell ^ Kanc) ^ 2 = ell ^ (2 * Kanc) := by
        rw [← Real.rpow_two (ell ^ Kanc), ← Real.rpow_mul (by linarith : 0 ≤ ell)]
        congr 1
        ring
      have hupperSq :
          (CJ * Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h) ^ 2 =
            CJ ^ 2 * (n : ℝ) * ell ^ (2 * Kanc) * h := by
        rw [show (CJ * Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h) ^ 2 =
            CJ ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 * (ell ^ Kanc) ^ 2 * (Real.sqrt h) ^ 2 by ring,
          Real.sq_sqrt hnreal.le, hsqrtSq, hpowerSq]
      exact hsquare.trans_eq hupperSq
    have hcancel :
        2 * (1 / ((n : ℝ) * ell ^ (2 * Kanc + deltaExp))) *
            (CJ ^ 2 * (n : ℝ) * ell ^ (2 * Kanc) * h) =
          2 * CJ ^ 2 * h / ell ^ deltaExp := by
      have hnne : (n : ℝ) ≠ 0 := hnreal.ne'
      have hellne : ell ^ (2 * Kanc) ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith) _).ne'
      have hdelne : ell ^ deltaExp ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith) _).ne'
      rw [Real.rpow_add (by linarith : 0 < ell)]
      field_simp [hnne, hellne, hdelne]
      <;> ring
    calc
      _ ≤ 2 * etaInfinity n Mη * (CJ ^ 2 * (n : ℝ) * ell ^ (2 * Kanc) * h) :=
        mul_le_mul_of_nonneg_left hJsq (by positivity)
      _ = 2 * CJ ^ 2 * h / ell ^ deltaExp := hcancel
      _ ≤ 2 * CJ ^ 2 * ell ^ (deltaExp / 2) / ell ^ deltaExp := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          mul_le_mul_of_nonneg_left hlogsquare (by positivity : 0 ≤ 2 * CJ ^ 2)
      _ ≤ 1 := by
        have hpowpos : 0 < ell ^ (deltaExp / 2) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hfactor : ell ^ deltaExp = ell ^ (deltaExp / 2) * ell ^ (deltaExp / 2) := by
          rw [← Real.rpow_add (by linarith : 0 < ell)]
          congr 1
          ring
        rw [hfactor]
        exact (div_le_one₀ (mul_pos hpowpos hpowpos)).2
          (mul_le_mul_of_nonneg_right hJgrow hpowpos.le)
  have hstepthree : ∀ E, epsilon ≤ E → E ≤ energyCap →
      2 * etaInfinity n Mη * E * Hf n ≤ Real.sqrt epsilon / 32 := by
    intro E hEmin hEcap
    have hEpos : 0 < E := lt_of_lt_of_le hepsilonPos hEmin
    have hsqrtEpsilon : Real.sqrt epsilon = ell ^ (-zeta / 2) := by
      rw [hepsilonEq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ ell)]
      congr 1
      ring
    rw [hrateEq, hsqrtEpsilon, hMη]
    have hcancel :
        2 * (1 / ((n : ℝ) * ell ^ (2 * Kanc + deltaExp))) *
            E * (CHf * (n : ℝ)) = 2 * CHf * E / ell ^ (2 * Kanc + deltaExp) := by
      field_simp [hnreal.ne', (Real.rpow_pos_of_pos (by linarith : 0 < ell) _).ne']
      <;> ring
    calc
      _ ≤ 2 * etaInfinity n Mη * E * (CHf * (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hHfbound.2 (by positivity)
      _ = 2 * CHf * E / ell ^ (2 * Kanc + deltaExp) := hcancel
      _ ≤ 2 * CHf * energyCap / ell ^ (2 * Kanc + deltaExp) := by
        gcongr
      _ ≤ (ell ^ (-zeta / 2)) / 32 := by
        apply (div_le_div_iff₀
          (Real.rpow_pos_of_pos (by linarith : 0 < ell) (2 * Kanc + deltaExp))
          (by norm_num : (0 : ℝ) < 32)).2
        have hpowcmp' : ell ^ (-zeta / 2) *
            ell ^ (2 * Kanc + deltaExp) = ell ^ (Mη - zeta / 2) := by
          rw [← Real.rpow_add (by linarith : 0 < ell)]
          rw [hMη]
          congr 1
          ring
        have hTaylor : 2 * CHf * energyCap * 32 ≤
            ell ^ (-zeta / 2) * ell ^ (2 * Kanc + deltaExp) := by
          rw [hpowcmp']
          nlinarith [hTaylorGrow]
        nlinarith [hTaylor]
  have hstepfour : ∀ E, epsilon ≤ E → E ≤ energyCap →
      4 * etaInfinity n Mη * Real.sqrt E * J n ≤
        paperStoppedRadius E epsilon nmu / 10 := by
    intro E hEmin hEcap
    have hEpos : 0 < E := lt_of_lt_of_le hepsilonPos hEmin
    have hratioTwo : 2 ≤ 2 * E / epsilon := by
      apply (le_div_iff₀ hepsilonPos).2
      nlinarith
    have hratioOne : 1 ≤ 2 * E / epsilon := le_trans (by norm_num) hratioTwo
    have hlogratio : Real.log 2 ≤ Real.log (2 * E / epsilon) :=
      Real.log_le_log (by norm_num) hratioTwo
    have hnmuEq : nmu = (n : ℝ) / ell ^ (Q + lambda) := by
      dsimp only [nmu]
      rw [Real.rpow_neg (by linarith : 0 ≤ ell)]
      ring
    have hradiusLower :
        4 * Real.sqrt (2 * Real.log 2) / Real.sqrt (n : ℝ) *
            ell ^ ((Q + lambda - zeta) / 2) ≤
          paperStoppedRadius E epsilon nmu := by
      apply (sq_le_sq₀ (by positivity) (paperStoppedRadius_nonneg E epsilon nmu)).mp
      rw [paperStoppedRadius_sq hEpos.le hnmuPos
        (Real.log_nonneg hratioOne)]
      have hformula := paperStoppedRadius_sq hEpos.le hnmuPos
        (Real.log_nonneg hratioOne)
      have hEratio : ell ^ (-zeta) ≤ E := by simpa only [hepsilonEq] using hEmin
      have hscaleCore : ell ^ (Q + lambda - zeta) ≤ E * ell ^ (Q + lambda) := by
        have hmul := mul_le_mul_of_nonneg_right hEratio
          (Real.rpow_nonneg (by linarith : 0 ≤ ell) (Q + lambda))
        have hexponent : -zeta + (Q + lambda) = Q + lambda - zeta := by ring
        rw [← Real.rpow_add (by linarith : 0 < ell)] at hmul
        simpa only [hexponent] using hmul
      have hscale :
          ell ^ ((Q + lambda - zeta) / 1) / (n : ℝ) ≤ E / nmu := by
        rw [hnmuEq]
        calc
          ell ^ ((Q + lambda - zeta) / 1) / (n : ℝ) ≤
              (E * ell ^ (Q + lambda)) / (n : ℝ) := by
            apply div_le_div_of_nonneg_right _ hnreal.le
            simpa only [show (Q + lambda - zeta) / 1 = Q + lambda - zeta by ring] using
              hscaleCore
          _ = E / ((n : ℝ) / ell ^ (Q + lambda)) := by
            field_simp [hnreal.ne',
              (Real.rpow_pos_of_pos (by linarith : 0 < ell) (Q + lambda)).ne']
            <;> ring
      have hloglower : Real.log 2 ≤ Real.log (2 * E / epsilon) := hlogratio
      have hterm := mul_le_mul hscale hloglower
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        (div_nonneg hEpos.le hnmuPos.le)
      have hsquare :
          (4 * Real.sqrt (2 * Real.log 2) / Real.sqrt (n : ℝ) *
            ell ^ ((Q + lambda - zeta) / 2)) ^ 2 =
            32 * (ell ^ (Q + lambda - zeta) / (n : ℝ)) * Real.log 2 := by
        have hpowSq :
            (ell ^ ((Q + lambda - zeta) / 2)) ^ 2 = ell ^ (Q + lambda - zeta) := by
          rw [← Real.rpow_two (ell ^ ((Q + lambda - zeta) / 2)),
            ← Real.rpow_mul (by linarith : 0 ≤ ell)]
          congr 1
          ring
        have hsqrtConst : (4 * Real.sqrt (2 * Real.log 2)) ^ 2 = 32 * Real.log 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        have hconst :
            (4 * Real.sqrt (2 * Real.log 2) / Real.sqrt (n : ℝ)) ^ 2 =
              32 * Real.log 2 / (n : ℝ) := by
          rw [div_pow, hsqrtConst, Real.sq_sqrt hnreal.le]
        calc
          _ = (4 * Real.sqrt (2 * Real.log 2) / Real.sqrt (n : ℝ)) ^ 2 *
              (ell ^ ((Q + lambda - zeta) / 2)) ^ 2 := by ring
          _ = (32 * Real.log 2 / (n : ℝ)) * ell ^ (Q + lambda - zeta) := by
            rw [hconst, hpowSq]
          _ = 32 * (ell ^ (Q + lambda - zeta) / (n : ℝ)) * Real.log 2 := by ring
      rw [hsquare]
      have hscale' : ell ^ (Q + lambda - zeta) / (n : ℝ) ≤ E / nmu := by
        have hrewrite : (Q + lambda - zeta) / 1 = Q + lambda - zeta := by ring
        simpa only [hrewrite] using hscale
      have hprod := mul_le_mul hscale' hloglower
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        (div_nonneg hEpos.le hnmuPos.le)
      have hscaleNonneg : 0 ≤ ell ^ (Q + lambda - zeta) / (n : ℝ) := by positivity
      have hlogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hprod32 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 32)
      calc
        _ = 32 * (ell ^ (Q + lambda - zeta) / (n : ℝ) * Real.log 2) := by ring
        _ ≤ 32 * (E / nmu * Real.log (2 * E / epsilon)) := hprod32
        _ = _ := by ring
    have hsqrtE : Real.sqrt E ≤ Real.sqrt energyCap := Real.sqrt_le_sqrt hEcap
    have hlogGrowth : Real.sqrt h ≤ ell ^ (candidateExponent / 2) := by
      simpa only [Real.sqrt_eq_rpow] using hlogsqrt
    rw [hrateEq, hMη]
    have hleftBound :
        4 * (1 / ((n : ℝ) * ell ^ (2 * Kanc + deltaExp))) *
            Real.sqrt E * J n ≤
          4 * CJ * Real.sqrt energyCap * Real.sqrt h /
            (Real.sqrt (n : ℝ) * ell ^ (Kanc + deltaExp)) := by
      have hJcap : 0 ≤ CJ * Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h := by
        positivity
      have heta : 0 ≤ 4 * (1 / ((n : ℝ) * ell ^ (2 * Kanc + deltaExp))) := by
        positivity
      have hstepCoeff : 0 ≤
          4 * (1 / ((n : ℝ) * ell ^ (2 * Kanc + deltaExp))) * Real.sqrt E := by
        positivity
      have hfirst := mul_le_mul_of_nonneg_left hJbound.2
        hstepCoeff
      calc
        _ ≤ 4 * (1 / ((n : ℝ) * ell ^ (2 * Kanc + deltaExp))) *
            Real.sqrt E * (CJ * Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h) := by
          exact hfirst
        _ ≤ 4 * (1 / ((n : ℝ) * ell ^ (2 * Kanc + deltaExp))) *
            Real.sqrt energyCap * (CJ * Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrtE heta) hJcap
        _ = 4 * CJ * Real.sqrt energyCap * Real.sqrt h /
            (Real.sqrt (n : ℝ) * ell ^ (Kanc + deltaExp)) := by
          have hexponent : 2 * Kanc + deltaExp = Kanc + (Kanc + deltaExp) := by ring
          rw [hexponent, Real.rpow_add (by linarith : 0 < ell)]
          rw [← Real.sq_sqrt hnreal.le]
          field_simp [hnreal.ne', (Real.rpow_pos_of_pos (by linarith : 0 < ell) _).ne']
          <;> ring_nf
          <;> simp [Real.sqrt_sq_eq_abs, Real.sqrt_nonneg]
    have hmargin :
        4 * etaInfinity n Mη * Real.sqrt E * J n ≤
          (4 * Real.sqrt (2 * Real.log 2) / Real.sqrt (n : ℝ) *
            ell ^ ((Q + lambda - zeta) / 2)) / 10 := by
      rw [hrateEq, hMη]
      calc
        _ ≤ 4 * CJ * Real.sqrt energyCap * Real.sqrt h /
            (Real.sqrt (n : ℝ) * ell ^ (Kanc + deltaExp)) := hleftBound
        _ ≤ (4 * Real.sqrt (2 * Real.log 2) / Real.sqrt (n : ℝ) *
            ell ^ ((Q + lambda - zeta) / 2)) / 10 := by
          have hCandPos : 0 < Real.sqrt (2 * Real.log 2) := by positivity
          have hradPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
          have hellpowPos : 0 < ell ^ (Kanc + deltaExp) :=
            Real.rpow_pos_of_pos (by linarith) _
          have hgammaPos : 0 < (Q + lambda - zeta) / 2 := by linarith
          have hscaleExponent :
              Kanc + deltaExp + (Q + lambda - zeta) / 2 = candidateExponent := by
            dsimp [candidateExponent]
            rw [hMη]
            ring
          have hprodHalf :
              ((10 * CJ * Real.sqrt energyCap) / Real.sqrt (2 * Real.log 2)) *
                  Real.sqrt h ≤ ell ^ (candidateExponent / 2) *
                    ell ^ (candidateExponent / 2) :=
            mul_le_mul hCandidateGrow hlogsqrt (by positivity) (by positivity)
          have hprodPow :
              ell ^ (candidateExponent / 2) * ell ^ (candidateExponent / 2) =
                ell ^ candidateExponent := by
            rw [← Real.rpow_add (by linarith : 0 < ell)]
            congr 1
            ring
          have hprodBound :
              10 * CJ * Real.sqrt energyCap * Real.sqrt h ≤
                Real.sqrt (2 * Real.log 2) * ell ^ candidateExponent := by
            calc
              _ = Real.sqrt (2 * Real.log 2) *
                  (((10 * CJ * Real.sqrt energyCap) / Real.sqrt (2 * Real.log 2)) *
                    Real.sqrt h) := by field_simp
              _ ≤ Real.sqrt (2 * Real.log 2) *
                  (ell ^ (candidateExponent / 2) * ell ^ (candidateExponent / 2)) :=
                mul_le_mul_of_nonneg_left hprodHalf hCandPos.le
              _ = _ := by rw [hprodPow]
          have hcombinedPower :
              ell ^ ((Q + lambda - zeta) / 2) * ell ^ (Kanc + deltaExp) =
                ell ^ candidateExponent := by
            rw [← Real.rpow_add (by linarith : 0 < ell)]
            apply congrArg (fun exponent : ℝ => ell ^ exponent)
            dsimp [candidateExponent]
            rw [hMη]
            ring
          have hrhsEq :
              (4 * Real.sqrt (2 * Real.log 2) / Real.sqrt (n : ℝ) *
                ell ^ ((Q + lambda - zeta) / 2)) / 10 =
                (4 * Real.sqrt (2 * Real.log 2) *
                  ell ^ ((Q + lambda - zeta) / 2)) / (10 * Real.sqrt (n : ℝ)) := by
            field_simp [hradPos.ne']
          rw [hrhsEq]
          apply (div_le_div_iff₀
            (mul_pos hradPos hellpowPos)
            (mul_pos (by norm_num : (0 : ℝ) < 10) hradPos)).2
          rw [mul_assoc, mul_assoc]
          have hmul := mul_le_mul_of_nonneg_right hprodBound hradPos.le
          rw [← hcombinedPower] at hmul
          ring_nf at hmul ⊢
          nlinarith [hmul]
    exact hmargin.trans (div_le_div_of_nonneg_right hradiusLower (by norm_num))
  change ∀ E, epsilon ≤ E → E ≤ energyCap →
    2 * etaInfinity n Mη * HL n ≤ 1 ∧
      2 * etaInfinity n Mη * J n ^ 2 ≤ 1 ∧
      2 * etaInfinity n Mη * E * Hf n ≤ Real.sqrt epsilon / 32 ∧
      4 * etaInfinity n Mη * Real.sqrt E * J n ≤
        paperStoppedRadius E epsilon nmu / 10
  intro E hEmin hEcap
  exact ⟨hstepone, hsteptwo, hstepthree E hEmin hEcap,
    hstepfour E hEmin hEcap⟩

end

end MMNNTrain
