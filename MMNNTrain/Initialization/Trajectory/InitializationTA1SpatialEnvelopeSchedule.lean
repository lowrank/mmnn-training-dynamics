import MMNNTrain.Dynamics.Schedules.ScheduledFixedFilterSpatialCapture
import MMNNTrain.Paper.EntryAmplitude
import MMNNTrain.Dynamics.Schedules.ExponentLedger
import MMNNTrain.Dynamics.Descent.CandidateRadiusBudget
import MMNNTrain.Initialization.Trajectory.InitializationPaperStoppedKernelScale
import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickFineGridLogarithmicSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scalar schedule for the TA1 spatial kernel envelope

The first-kick field lemma already pays both field thresholds together with
the center-amplitude correction.  This module converts those two bounds into
the exact normalized-kernel envelope required by the paper's capture lemma,
then compares it with the selected inverse-log spectral tolerance.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

set_option maxHeartbeats 500000 in
/-- The scheduled TA1 field caps reduce the spatial kernel envelope to the
usual `L₁² d` scale. -/
theorem scheduledTA1KernelMotionEnvelope_le_of_TA1FieldCaps
    (target : RealTrigPolynomial) {n r : ℕ} (D etaKick ballRadius L₁ : ℝ)
    (hn : 1 ≤ n) (hr : 0 < r) (hballRadius : 0 ≤ ballRadius)
    (hL₁ : 1 ≤ L₁) (hd : 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius ≤ 1)
    (hfirst : postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ) +
      2 * Real.sqrt ((n : ℝ) / (r : ℝ)) *
        (|etaKick| * Real.sqrt (n : ℝ) * scheduledTA1ResidualCap target n r D) ≤ L₁)
    (hmatrix : postKickMatrixFieldGaussianGridThreshold n r D + 1 / (n : ℝ) +
      (2 * Real.sqrt (n : ℝ) / (r : ℝ)) *
        (|etaKick| * Real.sqrt (n : ℝ) * scheduledTA1ResidualCap target n r D) ≤
          L₁ / Real.sqrt (r : ℝ)) :
    scheduledTA1KernelMotionEnvelope target n r D etaKick ballRadius ≤
      56 * L₁ ^ 2 * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius) := by
  let centerEnergy := scheduledTA1CenterAmplitudeEnergy target n r D etaKick
  let rowCap := 2 * (n : ℝ) / (r : ℝ)
  let fourthCap := 2 * (n : ℝ) / (r : ℝ) ^ 2
  let amplitudeCap := 2 * ballRadius ^ 2 + 2 * centerEnergy
  let amplitudeKickCap := Real.sqrt (fourthCap * centerEnergy)
  let Tfirst := postKickFirstFieldGaussianGridThreshold n D
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
  let Hfield := 1 / (n : ℝ)
  let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
  let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
  let Uρ := Real.sqrt rowCap * ballRadius +
    (Tmatrix + Hfield + amplitudeKickCap) *
      Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  let kickAmplitude := |etaKick| * Real.sqrt (n : ℝ) *
    scheduledTA1ResidualCap target n r D
  let firstKick := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * kickAmplitude
  let matrixKick := (2 * Real.sqrt (n : ℝ) / (r : ℝ)) * kickAmplitude
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrow : 0 ≤ rowCap := by dsimp [rowCap]; positivity
  have hcenter : 0 ≤ centerEnergy := by
    dsimp [centerEnergy, scheduledTA1CenterAmplitudeEnergy]
    positivity
  have hresidual : 0 ≤ scheduledTA1ResidualCap target n r D := by
    unfold scheduledTA1ResidualCap
    exact add_nonneg
      (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hkick : 0 ≤ kickAmplitude := by
    dsimp [kickAmplitude]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hresidual
  have hfirstField : 0 ≤ Tfirst + Hfield := by
    apply add_nonneg
    · exact postKickFirstFieldGaussianGridThreshold_nonneg n D
    · dsimp [Hfield]
      positivity
  have hmatrixField : 0 ≤ Tmatrix + Hfield := by
    apply add_nonneg
    · exact postKickMatrixFieldGaussianGridThreshold_nonneg n r D
    · dsimp [Hfield]
      positivity
  have hfirstTotal : Tfirst + Hfield + firstKick ≤ L₁ := by
    simpa [firstKick, kickAmplitude, Tfirst, Hfield] using hfirst
  have hmatrixKick : Tmatrix + Hfield + matrixKick ≤ L₁ / Real.sqrt (r : ℝ) := by
    simpa [matrixKick, kickAmplitude, Tmatrix, Hfield] using hmatrix
  have hmatrixKickNonneg : 0 ≤ matrixKick := by dsimp [matrixKick, kickAmplitude]; positivity
  have hmatrixKickRoot : 0 ≤ L₁ / Real.sqrt (r : ℝ) := by positivity
  have hkSq : kickAmplitude ^ 2 = centerEnergy := by rfl
  have hAmpKick : amplitudeKickCap ≤ matrixKick := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hmatrixKickNonneg).1
    have hAmpSq : amplitudeKickCap ^ 2 = fourthCap * centerEnergy := by
      dsimp [amplitudeKickCap]
      rw [Real.sq_sqrt (by positivity)]
    have hMatrixSq : matrixKick ^ 2 = 2 * (fourthCap * centerEnergy) := by
      have hcoef : (2 * Real.sqrt (n : ℝ) / (r : ℝ)) ^ 2 =
          2 * fourthCap := by
        dsimp [fourthCap]
        rw [div_pow, mul_pow, Real.sq_sqrt hnReal.le]
        field_simp [ne_of_gt hrReal]
      calc
        matrixKick ^ 2 =
            (2 * Real.sqrt (n : ℝ) / (r : ℝ)) ^ 2 * kickAmplitude ^ 2 := by
          dsimp [matrixKick]
          rw [mul_pow]
        _ = 2 * (fourthCap * centerEnergy) := by
          rw [hcoef, hkSq]
          ring
    rw [hAmpSq, hMatrixSq]
    nlinarith [mul_nonneg (show 0 ≤ fourthCap by positivity)
      (show 0 ≤ centerEnergy by exact hcenter)]
  have hdρSq : dρ ^ 2 = 4 * ((n : ℝ) / (r : ℝ)) * ballRadius ^ 2 := by
    dsimp [dρ]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hfirstKickSq : firstKick ^ 2 =
      4 * ((n : ℝ) / (r : ℝ)) * centerEnergy := by
    dsimp [firstKick]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hkSq]
    ring
  have hradEnergy : rowCap * amplitudeCap = dρ ^ 2 + firstKick ^ 2 := by
    dsimp [rowCap, amplitudeCap]
    rw [hdρSq, hfirstKickSq]
    ring
  have hLsq : Lρ ^ 2 ≤ 2 * (L₁ ^ 2 + dρ ^ 2) := by
    dsimp [Lρ]
    rw [Real.sq_sqrt (by positivity)]
    rw [hradEnergy]
    have hfirstKickNonneg : 0 ≤ firstKick := by
      dsimp [firstKick]
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hkick
    have hsum : (Tfirst + Hfield) ^ 2 + firstKick ^ 2 ≤ L₁ ^ 2 := by
      have hsumSq : (Tfirst + Hfield) ^ 2 + firstKick ^ 2 ≤
          (Tfirst + Hfield + firstKick) ^ 2 := by
        nlinarith [mul_nonneg hfirstField hfirstKickNonneg]
      have htotalSq : (Tfirst + Hfield + firstKick) ^ 2 ≤ L₁ ^ 2 :=
        (sq_le_sq₀ (by positivity) (by linarith [hL₁])).2 hfirstTotal
      exact hsumSq.trans htotalSq
    nlinarith
  have hLρ : Lρ ≤ 2 * L₁ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    have hdL : dρ ≤ L₁ := by dsimp [dρ]; linarith
    have hdNonneg : 0 ≤ dρ := by dsimp [dρ]; positivity
    have hdSq : dρ ^ 2 ≤ L₁ ^ 2 := by nlinarith
    nlinarith [hLsq, hdSq]
  have hrootRow : Real.sqrt rowCap * ballRadius ≤ dρ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    have hx : 0 ≤ ((n : ℝ) / (r : ℝ)) * ballRadius ^ 2 := by positivity
    have hleftSq : (Real.sqrt rowCap * ballRadius) ^ 2 =
        2 * ((n : ℝ) / (r : ℝ) * ballRadius ^ 2) := by
      dsimp [rowCap]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hrReal]
      <;> ring
    calc
      (Real.sqrt rowCap * ballRadius) ^ 2 =
          2 * ((n : ℝ) / (r : ℝ) * ballRadius ^ 2) := hleftSq
      _ ≤ 4 * ((n : ℝ) / (r : ℝ) * ballRadius ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hx
      _ = dρ ^ 2 := by rw [hdρSq]; ring
  have hmatrixRadius :
      Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2) / Real.sqrt (r : ℝ) ≤ dρ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    have hleftSq :
        (Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2) /
            Real.sqrt (r : ℝ)) ^ 2 =
          2 * ((n : ℝ) + 1) * ballRadius ^ 2 / (r : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hrightSq : dρ ^ 2 = 4 * ((n : ℝ) / (r : ℝ)) * ballRadius ^ 2 := by
      dsimp [dρ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hleftSq, hrightSq]
    apply (div_le_iff₀ hrReal).2
    calc
      2 * ((n : ℝ) + 1) * ballRadius ^ 2 ≤
          4 * (n : ℝ) * ballRadius ^ 2 := by
        have hnrealOne : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have hcoef : 2 * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg ballRadius)
      _ = (4 * ((n : ℝ) / (r : ℝ)) * ballRadius ^ 2) * (r : ℝ) := by
        field_simp [ne_of_gt hrReal]
        <;> ring
  have hsecondField :
      (Tmatrix + Hfield + amplitudeKickCap) ≤ L₁ / Real.sqrt (r : ℝ) := by
    calc
      Tmatrix + Hfield + amplitudeKickCap ≤
          Tmatrix + Hfield + matrixKick := by
            change (Tmatrix + Hfield) + amplitudeKickCap ≤
              (Tmatrix + Hfield) + matrixKick
            linarith [hAmpKick]
      _ ≤ L₁ / Real.sqrt (r : ℝ) := hmatrixKick
  have hUρ : Uρ ≤ (L₁ + 1) * dρ := by
    dsimp [Uρ]
    have hsecond := mul_le_mul_of_nonneg_right hsecondField
      (Real.sqrt_nonneg (2 * ((n : ℝ) + 1) * ballRadius ^ 2))
    have hsecond' :
        (Tmatrix + Hfield + amplitudeKickCap) *
            Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2) ≤ L₁ * dρ := by
      calc
        _ ≤ (L₁ / Real.sqrt (r : ℝ)) *
              Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2) := hsecond
        _ = L₁ * (Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2) /
              Real.sqrt (r : ℝ)) := by ring
        _ ≤ L₁ * dρ := mul_le_mul_of_nonneg_left hmatrixRadius (by linarith)
    calc
      _ ≤ dρ + L₁ * dρ := add_le_add hrootRow hsecond'
      _ = (L₁ + 1) * dρ := by ring
  have hdρNonneg : 0 ≤ dρ := by dsimp [dρ]; positivity
  have hUρNonneg : 0 ≤ Uρ := by
    dsimp [Uρ]
    positivity
  have hUρBound : Uρ ≤ 2 * L₁ * dρ := by
    calc
      Uρ ≤ (L₁ + 1) * dρ := hUρ
      _ ≤ 2 * L₁ * dρ := by
        apply mul_le_mul_of_nonneg_right _ hdρNonneg
        linarith
  have h2LPlusU : 2 * Lρ + Uρ ≤ 6 * L₁ := by
    have hdρle : dρ ≤ 1 := hd
    calc
      2 * Lρ + Uρ ≤ 2 * (2 * L₁) + 2 * L₁ * dρ :=
        add_le_add (mul_le_mul_of_nonneg_left hLρ (by norm_num)) hUρBound
      _ = 4 * L₁ + 2 * L₁ * dρ := by ring
      _ ≤ 4 * L₁ + 2 * L₁ :=
        by nlinarith [hdρle, hL₁]
      _ = 6 * L₁ := by ring
  have hEnvelope :
      8 * dρ + 4 * Uρ * (2 * Lρ + Uρ) ≤ 56 * L₁ ^ 2 * dρ := by
    have hmain := mul_le_mul_of_nonneg_left h2LPlusU (by positivity : 0 ≤ 4 * Uρ)
    have hproduct : 4 * Uρ * (2 * Lρ + Uρ) ≤ 48 * L₁ ^ 2 * dρ := by
      calc
        _ ≤ (4 * Uρ) * (6 * L₁) := hmain
        _ = 24 * L₁ * Uρ := by ring
        _ ≤ 24 * L₁ * (2 * L₁ * dρ) :=
          mul_le_mul_of_nonneg_left hUρBound (by positivity)
        _ = 48 * L₁ ^ 2 * dρ := by ring
    have hd2 : dρ ≤ L₁ ^ 2 * dρ := by
      have hsq : 1 ≤ L₁ ^ 2 := by nlinarith [hL₁]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq hdρNonneg
    calc
      8 * dρ + 4 * Uρ * (2 * Lρ + Uρ) ≤
          8 * dρ + 48 * L₁ ^ 2 * dρ := by linarith [hproduct]
      _ ≤ 8 * (L₁ ^ 2 * dρ) + 48 * L₁ ^ 2 * dρ := by
        nlinarith [mul_le_mul_of_nonneg_left hd2 (by norm_num : 0 ≤ (8 : ℝ))]
      _ = 56 * L₁ ^ 2 * dρ := by ring
  have hdefs :
      scheduledTA1KernelMotionEnvelope target n r D etaKick ballRadius =
        8 * dρ + 4 * Uρ * (2 * Lρ + Uρ) := by rfl
  rw [hdefs]
  exact hEnvelope

set_option maxHeartbeats 500000 in
/-- Any fixed power of `log log n` is eventually absorbed by an arbitrarily
small positive power of `log n`. -/
private theorem eventually_logLog_seventh_le_log_rpow
    {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop,
      (Real.log (Real.log (n : ℝ))) ^ (7 : ℕ) ≤
        (Real.log (n : ℝ)) ^ q := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < q / 14)).comp_tendsto hlog
  filter_upwards [hsub.eventuallyLE,
    hlog.eventually (eventually_ge_atTop (2 : ℝ))] with n hsub hlarge
  have hell : 1 < Real.log (n : ℝ) := by linarith
  have hloglog : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hell
  have hbase : Real.log (Real.log (n : ℝ)) ≤
      (Real.log (n : ℝ)) ^ (q / 14) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos hloglog,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < Real.log (n : ℝ)) _)] using hsub
  have hpowsmall := Real.rpow_le_rpow hloglog.le hbase (by norm_num : (0 : ℝ) ≤ 7)
  have hpower : ((Real.log (n : ℝ)) ^ (q / 14)) ^ (7 : ℕ) =
      (Real.log (n : ℝ)) ^ (q / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log (n : ℝ))]
    congr 1
    ring
  have hlast : (Real.log (n : ℝ)) ^ (q / 2) ≤
      (Real.log (n : ℝ)) ^ q :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log (n : ℝ)) (by linarith)
  calc
    (Real.log (Real.log (n : ℝ))) ^ (7 : ℕ) ≤
        ((Real.log (n : ℝ)) ^ (q / 14)) ^ (7 : ℕ) := by
          exact pow_le_pow_left₀ hloglog.le hbase 7
    _ = (Real.log (n : ℝ)) ^ (q / 2) := hpower
    _ ≤ (Real.log (n : ℝ)) ^ q := hlast

set_option maxHeartbeats 1000000 in
/-- On the manuscript's selected logarithmic schedule, the actual first-kick
kernel-motion envelope fits the exact `lem: decay iii` tolerance, uniformly
for entry energies between the inverse-log threshold and a fixed energy cap.
The only probabilistic input is the already-proved scheduled `T A₁` field-cap
lemma; no envelope-fit premise is assumed. -/
theorem eventually_selectedTA1KernelMotionEnvelope_fits_decayTolerance
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let Q := selectedQExponent zeta Keff deltaExp
      let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
      let Kanc := selectedAnchorExponent lambda
      let R := selectedRankExponent Kanc Q lambda zeta deltaExp
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let epsilon := logarithmicTailTolerance n zeta
      let mu := ell ^ (-(Q + lambda))
      ∀ E, epsilon ≤ E → E ≤ energyCap →
        scheduledTA1KernelMotionEnvelope target n r Dfield
            (etaKick n r (ell ^ lambda))
            (paperStoppedRadius E epsilon ((n : ℝ) * mu)) ≤
          min (mu / 8)
            (mu * Real.sqrt epsilon /
              (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon))) := by
  have hQ : 0 < selectedQExponent zeta Keff deltaExp :=
    selectedQExponent_pos hzeta.le hKeff hdelta
  have hlam : 0 < selectedLambdaExponent zeta Ktgt Ksh deltaExp :=
    selectedLambdaExponent_pos hzeta.le hKtgt hKsh hdelta
  have hKanc : 1 ≤ selectedAnchorExponent
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) := le_max_left _ _
  have hR : 2 ≤ selectedRankExponent
      (selectedAnchorExponent (selectedLambdaExponent zeta Ktgt Ksh deltaExp))
      (selectedQExponent zeta Keff deltaExp)
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) zeta deltaExp := by
    simp only [selectedRankExponent]
    have hQnonneg : 0 ≤ selectedQExponent zeta Keff deltaExp := hQ.le
    have hlamnonneg : 0 ≤ selectedLambdaExponent zeta Ktgt Ksh deltaExp := hlam.le
    nlinarith [hzeta.le, hdelta.le, hKanc, hQnonneg, hlamnonneg]
  have hfield := eventually_postKickTA1_scheduledFieldCaps
    hR hDfield hlam target htarget
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hlog.eventually (eventually_ge_atTop (2 : ℝ))
  have hlogloglarge := hlog.eventually (eventually_ge_atTop (Real.exp 1))
  have hloglogPow := eventually_logLog_seventh_le_log_rpow
    (by linarith : 0 < deltaExp / 2)
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
  let Kanc := selectedAnchorExponent lambda
  let R := selectedRankExponent Kanc Q lambda zeta deltaExp
  let s := Q + lambda
  let gapRadius := R - s - deltaExp / 2
  let Clog := |Real.log (2 * energyCap)| + zeta + 1
  let Cfield := 200 * (Dfield + 20)
  let Cdisp := 128 * energyCap * Clog
  let Cenv := 56 ^ 2 * Cfield ^ 4 * Cdisp
  let Ctarget := 1024 ^ 2 * (2 * energyCap) * Clog ^ 2
  let Cprod := Cenv * Ctarget
  have hgapRadius : 0 < gapRadius := by
    dsimp [gapRadius, R, s, Q, lambda, Kanc]
    simp only [selectedRankExponent]
    nlinarith [hQ, hlam, hKanc, hzeta, hdelta]
  have hClog : 0 < Clog := by dsimp [Clog]; positivity
  have hCfield : 0 < Cfield := by dsimp [Cfield]; linarith
  have hCdisp : 0 < Cdisp := by dsimp [Cdisp]; positivity
  have hCenv : 0 < Cenv := by dsimp [Cenv]; positivity
  have hCtarget : 0 < Ctarget := by dsimp [Ctarget]; positivity
  have hCprod : 0 < Cprod := by dsimp [Cprod]; positivity
  have hCprodLarge : ∀ᶠ n : ℕ in atTop,
      Cprod ≤ (Real.log (n : ℝ)) ^ (deltaExp / 2) := by
    have hp : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (deltaExp / 2))
        atTop atTop :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < deltaExp / 2)).comp hlog
    exact hp.eventually (eventually_ge_atTop Cprod)
  have hCdispLarge : ∀ᶠ n : ℕ in atTop,
      Cdisp ≤ (Real.log (n : ℝ)) ^ gapRadius := by
    have hp : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ gapRadius)
        atTop atTop := (tendsto_rpow_atTop hgapRadius).comp hlog
    exact hp.eventually (eventually_ge_atTop Cdisp)
  filter_upwards [hfield, hlarge, hlogloglarge, hloglogPow,
      hCprodLarge, hCdispLarge, eventually_ge_atTop (40 : ℕ)]
      with n hfield hlarge hlogloglarge hloglogPow hCprodLarge hCdispLarge hn
  dsimp only
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let h := Real.log ell
  let epsilon := logarithmicTailTolerance n zeta
  let mu := ell ^ (-s)
  let L₁ := 100 * (Dfield + 20) *
    (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnrealOne : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hell : 1 ≤ ell := by dsimp [ell]; linarith
  have hloglogOne : 1 ≤ h := by
    dsimp [h, ell]
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 1) hlogloglarge
  have hellpos : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hhpos : 0 < h := lt_of_lt_of_le zero_lt_one hloglogOne
  have hrankLower : ell ^ R ≤ (r : ℝ) := by
    dsimp [r, logarithmicHiddenRank]
    exact Nat.le_ceil _
  have hrankPos : 0 < (r : ℝ) := by
    have hpowPos := Real.rpow_pos_of_pos hellpos R
    linarith [hrankLower]
  have hrankNatPos : 0 < r := by exact_mod_cast hrankPos
  have hKancDef : Kanc = max 1 lambda := by rfl
  have hKancOne : 1 ≤ Kanc := by rw [hKancDef]; exact le_max_left _ _
  have hlamK : lambda ≤ Kanc := by rw [hKancDef]; exact le_max_right _ _
  have hpowLambda : ell ^ lambda ≤ ell ^ Kanc :=
    Real.rpow_le_rpow_of_exponent_le hell hlamK
  have hsqrtHPos : 0 < Real.sqrt h := Real.sqrt_pos.2 hhpos
  have hsqrtHone : 1 ≤ Real.sqrt h := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hloglogOne
  have hsqrtHle : Real.sqrt h ≤ h := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg (h - 1), Real.sq_sqrt hhpos.le]
  have hfieldCaps :
      postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ) +
          2 * Real.sqrt ((n : ℝ) / (r : ℝ)) *
            (|etaKick n r (ell ^ lambda)| * Real.sqrt (n : ℝ) *
              scheduledTA1ResidualCap target n r Dfield) ≤ L₁ ∧
        postKickMatrixFieldGaussianGridThreshold n r Dfield + 1 / (n : ℝ) +
          (2 * Real.sqrt (n : ℝ) / (r : ℝ)) *
          (|etaKick n r (ell ^ lambda)| * Real.sqrt (n : ℝ) *
              scheduledTA1ResidualCap target n r Dfield) ≤
          L₁ / Real.sqrt (r : ℝ) := by
    have hfield' := hfield
    dsimp [r, ell, L₁, scheduledTA1ResidualCap, logarithmicTailTolerance] at hfield' ⊢
    exact hfield'
  have hL₁ge : 1 ≤ L₁ := by
    dsimp [L₁]
    have hpowLambdaOne : 1 ≤ ell ^ lambda := Real.one_le_rpow hell hlam.le
    have hterm : 1 ≤ ell ^ lambda * Real.sqrt h := by
      calc
        1 ≤ ell ^ lambda := hpowLambdaOne
        _ ≤ ell ^ lambda * Real.sqrt h := by
          nlinarith [mul_nonneg (Real.rpow_nonneg hellpos.le lambda)
            (sub_nonneg.mpr hsqrtHone)]
    have hsum : 1 ≤ ell / Real.sqrt h + ell ^ lambda * Real.sqrt h := by
      have hnonneg : 0 ≤ ell / Real.sqrt h := by positivity
      linarith
    have hcoeff : 1 ≤ 100 * (Dfield + 20) := by linarith
    calc
      1 = 1 * 1 := by ring
      _ ≤ 100 * (Dfield + 20) *
          (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h) :=
        mul_le_mul hcoeff hsum (by norm_num) (by linarith)
  have hL₁cap : L₁ ≤ Cfield * ell ^ Kanc * h := by
    dsimp [L₁, Cfield]
    have hrootLe : ell / Real.sqrt h ≤ ell :=
      (div_le_iff₀ hsqrtHPos).2 (by nlinarith [hell])
    have hellK : ell ≤ ell ^ Kanc := by
      calc
        ell = ell ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ell ^ Kanc := Real.rpow_le_rpow_of_exponent_le hell hKancOne
    have hterm1 : ell / Real.sqrt h ≤ ell ^ Kanc * h := by
      calc
        _ ≤ ell := hrootLe
        _ ≤ ell ^ Kanc := hellK
        _ ≤ ell ^ Kanc * h := by nlinarith [Real.rpow_nonneg hellpos.le Kanc]
    have hterm2 : ell ^ lambda * Real.sqrt h ≤ ell ^ Kanc * h := by
      calc
        _ ≤ ell ^ Kanc * Real.sqrt h :=
          mul_le_mul_of_nonneg_right hpowLambda (Real.sqrt_nonneg h)
        _ ≤ ell ^ Kanc * h :=
          mul_le_mul_of_nonneg_left hsqrtHle (Real.rpow_nonneg hellpos.le Kanc)
    calc
      _ ≤ 100 * (Dfield + 20) * (ell ^ Kanc * h + ell ^ Kanc * h) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = Cfield * ell ^ Kanc * h := by dsimp [Cfield]; ring
  have hepsilonPos : 0 < epsilon := logarithmicTailTolerance_pos (by omega) zeta
  have hepsilonEq : epsilon = ell ^ (-zeta) := rfl
  have hepsilonInv : epsilon⁻¹ = ell ^ zeta := by
    rw [hepsilonEq, Real.rpow_neg hellpos.le, inv_inv]
  have hmuPos : 0 < mu := Real.rpow_pos_of_pos hellpos _
  have hmuEq : mu = ell ^ (-s) := rfl
  have hnmuPos : 0 < (n : ℝ) * mu := mul_pos hnreal hmuPos
  have hlogratioBounds : ∀ E, epsilon ≤ E → E ≤ energyCap →
      1 / 2 ≤ Real.log (2 * E / epsilon) ∧
        Real.log (2 * E / epsilon) ≤ Clog * h := by
    intro E hEmin hEcap
    have hEpos : 0 < E := lt_of_lt_of_le hepsilonPos hEmin
    constructor
    · have hratioTwo : 2 ≤ 2 * E / epsilon := by
        apply (le_div_iff₀ hepsilonPos).2
        exact mul_le_mul_of_nonneg_left hEmin (by norm_num)
      have hlogTwo : 1 / 2 ≤ Real.log 2 := by
        have h := Real.log_two_gt_d9
        exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803) h.le
      exact hlogTwo.trans (Real.log_le_log (by norm_num) hratioTwo)
    · have hratioEq : 2 * E / epsilon = (2 * E) * ell ^ zeta := by
        rw [div_eq_mul_inv, hepsilonInv]
      have hlogEq : Real.log (2 * E / epsilon) =
          Real.log (2 * E) + zeta * h := by
        rw [hratioEq, Real.log_mul (by positivity)
          (Real.rpow_pos_of_pos hellpos zeta).ne', Real.log_rpow hellpos]
      have hlogE : Real.log (2 * E) ≤ |Real.log (2 * energyCap)| := by
        have hle : 2 * E ≤ 2 * energyCap :=
          mul_le_mul_of_nonneg_left hEcap (by norm_num)
        have hmono := Real.log_le_log (by positivity : (0 : ℝ) < 2 * E) hle
        exact hmono.trans (le_abs_self _)
      rw [hlogEq]
      dsimp [Clog]
      have habsScale : |Real.log (2 * energyCap)| ≤
          |Real.log (2 * energyCap)| * h := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hloglogOne (abs_nonneg _)
      have hupper : Real.log (2 * E) + zeta * h ≤
          (|Real.log (2 * energyCap)| + zeta + 1) * h := by
        nlinarith only [hlogE, habsScale, hhpos]
      exact hupper
  have hradiusRankProduct : ell ^ (R - s) ≤ (r : ℝ) * mu := by
    have hmul := mul_le_mul_of_nonneg_right hrankLower hmuPos.le
    have hleft : ell ^ R * mu = ell ^ (R - s) := by
      rw [hmuEq, ← Real.rpow_add hellpos]
      congr 1 <;> dsimp [s] <;> ring
    simpa only [hleft] using hmul
  have hdenRankPos : 0 < ell ^ (R - s) := Real.rpow_pos_of_pos hellpos _
  have hratioRank : ∀ E, epsilon ≤ E → E ≤ energyCap →
      128 * E / ((r : ℝ) * mu) * Real.log (2 * E / epsilon) ≤
        Cdisp * ell ^ (s - R) * h := by
    intro E hEmin hEcap
    have hEpos : 0 < E := lt_of_lt_of_le hepsilonPos hEmin
    have hlogUpper := (hlogratioBounds E hEmin hEcap).2
    have hcoeff : E / ((r : ℝ) * mu) ≤ energyCap / ell ^ (R - s) := by
      calc
        _ ≤ energyCap / ((r : ℝ) * mu) :=
          div_le_div_of_nonneg_right hEcap (by positivity)
        _ ≤ energyCap / ell ^ (R - s) :=
          div_le_div_of_nonneg_left henergyCap.le hdenRankPos hradiusRankProduct
    have hreciprocal : (ell ^ (R - s))⁻¹ = ell ^ (s - R) := by
      rw [← Real.rpow_neg hellpos.le]
      congr 1
      dsimp [s]
      ring
    have hcoeff' : E / ((r : ℝ) * mu) ≤ energyCap * ell ^ (s - R) := by
      calc
        _ ≤ energyCap / ell ^ (R - s) := hcoeff
        _ = energyCap * ell ^ (s - R) := by rw [div_eq_mul_inv, hreciprocal]
    have hlogNonneg : 0 ≤ Real.log (2 * E / epsilon) :=
      le_trans (by norm_num) (hlogratioBounds E hEmin hEcap).1
    have hcoeffProductNonneg : 0 ≤ energyCap * ell ^ (s - R) :=
      mul_nonneg henergyCap.le (Real.rpow_nonneg hellpos.le _)
    have hscale := mul_le_mul hcoeff' hlogUpper hlogNonneg hcoeffProductNonneg
    calc
      _ = 128 * (E / ((r : ℝ) * mu)) * Real.log (2 * E / epsilon) := by ring
      _ ≤ 128 * (energyCap * ell ^ (s - R)) * (Clog * h) :=
        by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ 128 by norm_num)
      _ = Cdisp * ell ^ (s - R) * h := by dsimp [Cdisp]; ring
  have hdisplacementSq : ∀ E, epsilon ≤ E → E ≤ energyCap →
      (paperNormalizedStoppedDisplacement n r
          (paperStoppedRadius E epsilon ((n : ℝ) * mu))) ^ 2 ≤
        Cdisp * ell ^ (s - R) * h := by
    intro E hEmin hEcap
    have hEpos : 0 < E := lt_of_lt_of_le hepsilonPos hEmin
    have hlogNonneg : 0 ≤ Real.log (2 * E / epsilon) := by
      linarith [(hlogratioBounds E hEmin hEcap).1]
    have hformula := paperNormalizedStoppedDisplacement_paperRadius_sq
      (n := n) (r := r) (by omega) hrankNatPos
      hEpos.le hmuPos hlogNonneg
    exact hformula.trans_le (hratioRank E hEmin hEcap)
  have hdeltaExponent :
      R - 4 * Kanc - 3 * Q - 3 * lambda - zeta = deltaExp := by
    dsimp [R]
    simp only [selectedRankExponent]
    ring
  have hdispConstExponent : gapRadius + (s - R) + deltaExp / 2 = 0 := by
    dsimp [gapRadius, s]
    ring
  have htargetExponent :
      deltaExp + (4 * Kanc + s - R) = -(2 * s + zeta) := by
    have := hdeltaExponent
    dsimp [s]
    linarith
  intro E hEmin hEcap
  have hEpos : 0 < E := lt_of_lt_of_le hepsilonPos hEmin
  have hlogBounds := hlogratioBounds E hEmin hEcap
  have hlogNonneg : 0 ≤ Real.log (2 * E / epsilon) :=
    le_trans (by norm_num) hlogBounds.1
  let rho := paperStoppedRadius E epsilon ((n : ℝ) * mu)
  let d := paperNormalizedStoppedDisplacement n r rho
  have hrhoNonneg : 0 ≤ rho := paperStoppedRadius_nonneg E epsilon ((n : ℝ) * mu)
  have hdNonneg : 0 ≤ d := paperNormalizedStoppedDisplacement_nonneg n r hrhoNonneg
  have hdSq : d ^ 2 ≤ Cdisp * ell ^ (s - R) * h := by
    simpa only [d, rho] using hdisplacementSq E hEmin hEcap
  have hloglogToEll : h ^ 7 ≤ ell ^ (deltaExp / 2) := by
    simpa only [h, ell] using hloglogPow
  have hdispSmall : d ^ 2 ≤ 1 := by
    have hfactor : Cdisp * ell ^ (s - R) * h ≤ 1 := by
      calc
        _ ≤ ell ^ gapRadius * ell ^ (s - R) * ell ^ (deltaExp / 2) := by
          have hhle : h ≤ h ^ 7 := by
            calc
              h = h * 1 := by ring
              _ ≤ h * h ^ 6 := mul_le_mul_of_nonneg_left
                (one_le_pow₀ hloglogOne) (by positivity)
              _ = h ^ 7 := by ring
          have hhle' : h ≤ ell ^ (deltaExp / 2) := hhle.trans hloglogToEll
          calc
            Cdisp * ell ^ (s - R) * h =
                Cdisp * (ell ^ (s - R) * h) := by ring
            _ ≤ ell ^ gapRadius * (ell ^ (s - R) * h) :=
              mul_le_mul_of_nonneg_right hCdispLarge (by positivity)
            _ ≤ ell ^ gapRadius * (ell ^ (s - R) * ell ^ (deltaExp / 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hhle' (Real.rpow_nonneg hellpos.le _))
                (Real.rpow_nonneg hellpos.le _)
            _ = ell ^ gapRadius * ell ^ (s - R) * ell ^ (deltaExp / 2) := by ring
        _ = 1 := by
          rw [← Real.rpow_add hellpos, ← Real.rpow_add hellpos]
          rw [show gapRadius + (s - R) + deltaExp / 2 = 0 from hdispConstExponent]
          simp
    exact hdSq.trans hfactor
  have hdOne : d ≤ 1 :=
    (sq_le_sq₀ hdNonneg (by norm_num)).mp (by simpa using hdispSmall)
  have hfirst := hfieldCaps.1
  have hmatrix := hfieldCaps.2
  have hEnvelope := scheduledTA1KernelMotionEnvelope_le_of_TA1FieldCaps
    target Dfield (etaKick n r (ell ^ lambda)) rho L₁ (by omega : 1 ≤ n)
    hrankNatPos hrhoNonneg hL₁ge hdOne hfirst hmatrix
  have hTfirst : 0 ≤ postKickFirstFieldGaussianGridThreshold n Dfield :=
    postKickFirstFieldGaussianGridThreshold_nonneg n Dfield
  have hTmatrix : 0 ≤ postKickMatrixFieldGaussianGridThreshold n r Dfield :=
    postKickMatrixFieldGaussianGridThreshold_nonneg n r Dfield
  have henvNonneg : 0 ≤ scheduledTA1KernelMotionEnvelope target n r Dfield
      (etaKick n r (ell ^ lambda)) rho := by
    dsimp [scheduledTA1KernelMotionEnvelope]
    positivity
  have hL₁sq : L₁ ^ 2 ≤ Cfield ^ 2 * ell ^ (2 * Kanc) * h ^ 2 := by
    have hboundNonneg : 0 ≤ Cfield * ell ^ Kanc * h := by positivity
    have hsquare := (sq_le_sq₀ (by positivity) hboundNonneg).2 hL₁cap
    have hpowSq : (ell ^ Kanc) ^ 2 = ell ^ (2 * Kanc) := by
      calc
        (ell ^ Kanc) ^ 2 = ell ^ (Kanc * 2) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hellpos.le]
        _ = ell ^ (2 * Kanc) := by congr 1 <;> ring
    simp only [mul_pow, hpowSq] at hsquare
    exact hsquare
  have hL₁four : L₁ ^ 4 ≤ Cfield ^ 4 * ell ^ (4 * Kanc) * h ^ 4 := by
    have hboundNonneg : 0 ≤ Cfield ^ 2 * ell ^ (2 * Kanc) * h ^ 2 := by positivity
    have hsquare := (sq_le_sq₀ (by positivity) hboundNonneg).2 hL₁sq
    have hpowSq : (ell ^ (2 * Kanc)) ^ 2 = ell ^ (4 * Kanc) := by
      calc
        (ell ^ (2 * Kanc)) ^ 2 = ell ^ ((2 * Kanc) * 2) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hellpos.le]
        _ = ell ^ (4 * Kanc) := by congr 1 <;> ring
    simp only [mul_pow, hpowSq] at hsquare
    nlinarith only [hsquare]
  let envelope := scheduledTA1KernelMotionEnvelope target n r Dfield
    (etaKick n r (ell ^ lambda)) rho
  have hEnvelopeD : envelope ≤ 56 * L₁ ^ 2 * d := by
    simpa [envelope, d, paperNormalizedStoppedDisplacement] using hEnvelope
  have hEnvelopeSq : envelope ^ 2 ≤ Cenv * ell ^ (4 * Kanc + s - R) * h ^ 5 := by
    have hsquare := (sq_le_sq₀ henvNonneg (by positivity)).2 hEnvelopeD
    calc
      envelope ^ 2 ≤ (56 * L₁ ^ 2 * d) ^ 2 := by
        simpa only [envelope] using hsquare
      _ = 56 ^ 2 * L₁ ^ 4 * d ^ 2 := by ring
      _ ≤ 56 ^ 2 * (Cfield ^ 4 * ell ^ (4 * Kanc) * h ^ 4) *
            (Cdisp * ell ^ (s - R) * h) := by
        calc
          _ ≤ 56 ^ 2 * (Cfield ^ 4 * ell ^ (4 * Kanc) * h ^ 4) * d ^ 2 := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left hL₁four (by positivity)
            · positivity
          _ ≤ 56 ^ 2 * (Cfield ^ 4 * ell ^ (4 * Kanc) * h ^ 4) *
                (Cdisp * ell ^ (s - R) * h) := by
            exact mul_le_mul_of_nonneg_left hdSq (by positivity)
      _ = Cenv * ell ^ (4 * Kanc + s - R) * h ^ 5 := by
        have hexp : 4 * Kanc + s - R = 4 * Kanc + (s - R) := by ring
        dsimp [Cenv]
        rw [hexp]
        calc
          _ = 56 ^ 2 * Cfield ^ 4 * Cdisp *
              (ell ^ (4 * Kanc) * ell ^ (s - R)) * h ^ 5 := by ring
          _ = 56 ^ 2 * Cfield ^ 4 * Cdisp *
              ell ^ (4 * Kanc + (s - R)) * h ^ 5 := by
            rw [← Real.rpow_add hellpos]
  let tol := mu * Real.sqrt epsilon /
      (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon))
  have htolPos : 0 < tol := by
    dsimp [tol]
    have hlogPos : 0 < Real.log (2 * E / epsilon) :=
      lt_of_lt_of_le (by norm_num) hlogBounds.1
    positivity
  have htolSq : tol ^ 2 =
      mu ^ 2 * epsilon /
        (1024 ^ 2 * (2 * E) * Real.log (2 * E / epsilon) ^ 2) := by
    dsimp [tol]
    simp only [div_pow, mul_pow, Real.sq_sqrt hepsilonPos.le]
    rw [Real.sq_sqrt (show 0 ≤ 2 * E by positivity)]
  have htolSqLower :
      (ell ^ (-(2 * s + zeta))) / (Ctarget * h ^ 2) ≤ tol ^ 2 := by
    rw [htolSq]
    have hden :
        1024 ^ 2 * (2 * E) * Real.log (2 * E / epsilon) ^ 2 ≤
          Ctarget * h ^ 2 := by
      have hlogSq := (sq_le_sq₀ (by linarith [hlogBounds.1]) (by positivity)).2 hlogBounds.2
      calc
        _ ≤ 1024 ^ 2 * (2 * energyCap) * Real.log (2 * E / epsilon) ^ 2 := by
          have hE2 : 2 * E ≤ 2 * energyCap :=
            mul_le_mul_of_nonneg_left hEcap (by norm_num)
          have hmul := mul_le_mul_of_nonneg_right hE2 (sq_nonneg (Real.log (2 * E / epsilon)))
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1024 ^ 2)
        _ ≤ 1024 ^ 2 * (2 * energyCap) * (Clog * h) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hlogSq (by positivity)
        _ = Ctarget * h ^ 2 := by dsimp [Ctarget]; ring
    have hlogPos : 0 < Real.log (2 * E / epsilon) :=
      lt_of_lt_of_le (by norm_num) hlogBounds.1
    have hdenPos : 0 < 1024 ^ 2 * (2 * E) * Real.log (2 * E / epsilon) ^ 2 := by
      positivity
    have hnumEq : mu ^ 2 * epsilon = ell ^ (-(2 * s + zeta)) := by
      have hmuSq : mu ^ 2 = ell ^ (-2 * s) := by
        rw [hmuEq]
        calc
          (ell ^ (-s)) ^ 2 = ell ^ ((-s) * 2) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hellpos.le]
          _ = ell ^ (-2 * s) := by congr 1 <;> ring
      calc
        mu ^ 2 * epsilon = ell ^ (-2 * s) * ell ^ (-zeta) := by
          rw [hmuSq, hepsilonEq]
        _ = ell ^ (-2 * s + -zeta) := by
          rw [← Real.rpow_add hellpos]
        _ = ell ^ (-(2 * s + zeta)) := by congr 1 <;> ring
    rw [hnumEq]
    apply div_le_div_of_nonneg_left (Real.rpow_nonneg hellpos.le _) hdenPos
    exact hden
  have hcross :
      Cenv * ell ^ (4 * Kanc + s - R) * h ^ 5 ≤
        ell ^ (-(2 * s + zeta)) / (Ctarget * h ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < Ctarget * h ^ 2)).2
    have hscale : Cprod * h ^ 7 ≤ ell ^ deltaExp := by
      calc
        _ ≤ ell ^ (deltaExp / 2) * ell ^ (deltaExp / 2) := by
          exact mul_le_mul hCprodLarge hloglogToEll
            (by positivity) (by positivity)
      _ = ell ^ deltaExp := by
          rw [← Real.rpow_add hellpos]
          congr 1 <;> ring
    calc
      (Cenv * ell ^ (4 * Kanc + s - R) * h ^ 5) * (Ctarget * h ^ 2) =
          (Cprod * h ^ 7) * ell ^ (4 * Kanc + s - R) := by
            dsimp [Cprod]
            ring
      _ ≤ ell ^ deltaExp * ell ^ (4 * Kanc + s - R) :=
        mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hellpos.le _)
      _ = ell ^ (-(2 * s + zeta)) := by
        rw [← Real.rpow_add hellpos]
        congr 1 <;> exact htargetExponent
  have henvTolSq : envelope ^ 2 ≤ tol ^ 2 :=
    hEnvelopeSq.trans (hcross.trans htolSqLower)
  have henvTol : envelope ≤ tol :=
    (sq_le_sq₀ henvNonneg htolPos.le).mp henvTolSq
  have htolSmall : tol ≤ mu / 8 := by
    have hELeTwoE : E ≤ 2 * E := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hEpos.le
    have hrootOrder : Real.sqrt epsilon ≤ Real.sqrt (2 * E) :=
      Real.sqrt_le_sqrt (hEmin.trans hELeTwoE)
    have hfactor : Real.sqrt epsilon ≤ 128 * Real.sqrt (2 * E) *
        Real.log (2 * E / epsilon) := by
      have hlogHalf : (1 / 2 : ℝ) ≤ Real.log (2 * E / epsilon) := hlogBounds.1
      have hfactor' : 1 ≤ 128 * Real.log (2 * E / epsilon) := by
        nlinarith only [hlogHalf]
      calc
        Real.sqrt epsilon ≤ Real.sqrt (2 * E) := hrootOrder
        _ ≤ 128 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon) := by
          calc
            _ = Real.sqrt (2 * E) * 1 := by ring
            _ ≤ Real.sqrt (2 * E) * (128 * Real.log (2 * E / epsilon)) :=
              mul_le_mul_of_nonneg_left hfactor' (Real.sqrt_nonneg _)
            _ = _ := by ring
    have hfrac : Real.sqrt epsilon /
        (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon)) ≤ 1 / 8 := by
      have hlogPos : 0 < Real.log (2 * E / epsilon) :=
        lt_of_lt_of_le (by norm_num) hlogBounds.1
      have hdenomPos : 0 < 1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon) := by
        positivity
      apply (div_le_iff₀ hdenomPos).2
      calc
        Real.sqrt epsilon ≤ 128 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon) := hfactor
        _ = (1 / 8) * (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon)) := by
          ring
    dsimp [tol]
    calc
      mu * Real.sqrt epsilon /
          (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon)) =
        mu * (Real.sqrt epsilon /
          (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon))) := by ring
      _ ≤ mu * (1 / 8) :=
        mul_le_mul_of_nonneg_left hfrac hmuPos.le
      _ = mu / 8 := by ring
  have hminimum : min (mu / 8) tol = tol := min_eq_right htolSmall
  change envelope ≤ min (mu / 8) tol
  rw [hminimum]
  exact henvTol

set_option maxHeartbeats 1000000 in
/-- The selected TA1 schedule makes the manuscript stopped radius fit inside
the hidden-curve tube needed by the renewal margin.  This uses the already
proved first-kick kernel-motion envelope and the shell exponent margin; it
does not assert that the actual stopped trajectory is in the parameter ball
or that the center has the required old--new margin. -/
theorem eventually_selectedTA1StoppedRadius_fits_hiddenRenewalTube
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let Q := selectedQExponent zeta Keff deltaExp
      let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
      let Kanc := selectedAnchorExponent lambda
      let R := selectedRankExponent Kanc Q lambda zeta deltaExp
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let epsilon := logarithmicTailTolerance n zeta
      let mu := ell ^ (-(Q + lambda))
      ∀ E, epsilon ≤ E → E ≤ energyCap →
        Real.sqrt (2 * ((n : ℝ) + 1)) *
            paperStoppedRadius E epsilon ((n : ℝ) * mu) /
              Real.sqrt (r : ℝ) ≤
          ell ^ lambda / (3 * (ell ^ Ksh) ^ 2) := by
  have hQpos : 0 < selectedQExponent zeta Keff deltaExp :=
    selectedQExponent_pos hzeta.le hKeff hdelta
  have hlampos : 0 < selectedLambdaExponent zeta Ktgt Ksh deltaExp :=
    selectedLambdaExponent_pos hzeta.le hKtgt hKsh hdelta
  have hlamMargin :
      2 * Ksh + (1 / 2) + deltaExp ≤
        selectedLambdaExponent zeta Ktgt Ksh deltaExp := by
    unfold selectedLambdaExponent
    exact le_max_right _ _
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
  let Kanc := selectedAnchorExponent lambda
  let R := selectedRankExponent Kanc Q lambda zeta deltaExp
  have hmotion := eventually_selectedTA1KernelMotionEnvelope_fits_decayTolerance
    target hzeta hKeff hKtgt hKsh hdelta hDfield henergyCap htarget
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogLarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop (1 : ℝ))
  have hgapPos : 0 < lambda - 2 * Ksh := by
    dsimp [lambda]
    linarith [hlamMargin]
  have hscaleLarge : ∀ᶠ n : ℕ in atTop,
      3 ≤ (Real.log (n : ℝ)) ^ (lambda - 2 * Ksh) := by
    have hpow : Tendsto
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (lambda - 2 * Ksh)) atTop atTop :=
      (tendsto_rpow_atTop hgapPos).comp hlog
    exact hpow.eventually (eventually_ge_atTop (3 : ℝ))
  filter_upwards [hmotion, hlogLarge, hscaleLarge,
    eventually_ge_atTop (40 : ℕ)] with n hmotion hlogLarge hscaleLarge hn
  dsimp only
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let epsilon := logarithmicTailTolerance n zeta
  let mu := ell ^ (-(Q + lambda))
  have hell : 1 ≤ ell := by simpa [ell] using hlogLarge
  have hellpos : 0 < ell := by linarith
  have hmuLeOne : mu ≤ 1 := by
    dsimp [mu]
    exact Real.rpow_le_one_of_one_le_of_nonpos hell (by linarith [hQpos, hlampos])
  have hrankLower : ell ^ R ≤ (r : ℝ) := by
    dsimp [r, logarithmicHiddenRank]
    exact Nat.le_ceil _
  have hrankPos : 0 < (r : ℝ) := by
    exact (Real.rpow_pos_of_pos hellpos R).trans_le hrankLower
  have hrhoFit :
      1 ≤ ell ^ lambda / (3 * (ell ^ Ksh) ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 3 * (ell ^ Ksh) ^ 2)).2
    have hpowKshSq : (ell ^ Ksh) ^ 2 = ell ^ (2 * Ksh) := by
      calc
        (ell ^ Ksh) ^ 2 = ell ^ (Ksh * 2) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hellpos.le]
        _ = ell ^ (2 * Ksh) := by congr 1 <;> ring
    have hpowSplit : ell ^ lambda =
        ell ^ (lambda - 2 * Ksh) * ell ^ (2 * Ksh) := by
      rw [← Real.rpow_add hellpos]
      congr 1 <;> ring
    rw [hpowKshSq, hpowSplit]
    have hpowNonneg : 0 ≤ ell ^ (2 * Ksh) := Real.rpow_nonneg hellpos.le _
    have hmul := mul_le_mul_of_nonneg_right hscaleLarge hpowNonneg
    nlinarith
  intro E hEmin hEcap
  let rho := paperStoppedRadius E epsilon ((n : ℝ) * mu)
  let d := paperNormalizedStoppedDisplacement n r rho
  let envelope := scheduledTA1KernelMotionEnvelope target n r Dfield
    (etaKick n r (ell ^ lambda)) rho
  have hrhoNonneg : 0 ≤ rho := paperStoppedRadius_nonneg E epsilon ((n : ℝ) * mu)
  have hdNonneg : 0 ≤ d := paperNormalizedStoppedDisplacement_nonneg n r hrhoNonneg
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hTfirst : 0 ≤ postKickFirstFieldGaussianGridThreshold n Dfield :=
    postKickFirstFieldGaussianGridThreshold_nonneg n Dfield
  have hTmatrix : 0 ≤ postKickMatrixFieldGaussianGridThreshold n r Dfield :=
    postKickMatrixFieldGaussianGridThreshold_nonneg n r Dfield
  let centerEnergy := scheduledTA1CenterAmplitudeEnergy target n r Dfield
    (etaKick n r (ell ^ lambda))
  let rowCap := 2 * (n : ℝ) / (r : ℝ)
  let fourthCap := 2 * (n : ℝ) / (r : ℝ) ^ 2
  let amplitudeCap := 2 * rho ^ 2 + 2 * centerEnergy
  let amplitudeKickCap := Real.sqrt (fourthCap * centerEnergy)
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r Dfield
  let Hfield := 1 / (n : ℝ)
  let Lρ := Real.sqrt (2 * ((postKickFirstFieldGaussianGridThreshold n Dfield +
    Hfield) ^ 2 + rowCap * amplitudeCap))
  let Uρ := Real.sqrt rowCap * rho + (Tmatrix + Hfield + amplitudeKickCap) *
    Real.sqrt (2 * ((n : ℝ) + 1) * rho ^ 2)
  have hHfield : 0 ≤ Hfield := by dsimp [Hfield]; positivity
  have hUρ : 0 ≤ Uρ := by
    change 0 ≤ Real.sqrt rowCap * rho +
      (Tmatrix + Hfield + amplitudeKickCap) *
        Real.sqrt (2 * ((n : ℝ) + 1) * rho ^ 2)
    exact add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) hrhoNonneg)
      (mul_nonneg
        (add_nonneg (add_nonneg hTmatrix hHfield) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  have hLρ : 0 ≤ Lρ := by
    change 0 ≤ Real.sqrt _
    exact Real.sqrt_nonneg _
  have hEnvelopeLower : 8 * d ≤ envelope := by
    have hrest : 0 ≤ envelope - 8 * d := by
      change 0 ≤
        (8 * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * rho) +
          4 * Uρ * (2 * Lρ + Uρ)) -
          8 * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * rho)
      have hsum : 0 ≤ 2 * Lρ + Uρ :=
        add_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hLρ) hUρ
      have hterm : 0 ≤ 4 * Uρ * (2 * Lρ + Uρ) :=
        mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hUρ) hsum
      linarith
    linarith
  have hEnvelopeUpper : envelope ≤ mu / 8 := by
    have h := hmotion E hEmin hEcap
    exact h.trans (min_le_left _ _)
  have hdLeOne : d ≤ 1 := by
    have hscaled := hEnvelopeLower.trans hEnvelopeUpper
    nlinarith [hmuLeOne]
  have hcurveRadius :
      Real.sqrt (2 * ((n : ℝ) + 1)) * rho / Real.sqrt (r : ℝ) ≤ d := by
    have hnrealOne : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hcoeff :
        Real.sqrt (2 * ((n : ℝ) + 1)) / Real.sqrt (r : ℝ) ≤
          2 * Real.sqrt ((n : ℝ) / (r : ℝ)) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      have hleftSq :
          (Real.sqrt (2 * ((n : ℝ) + 1)) / Real.sqrt (r : ℝ)) ^ 2 =
            2 * ((n : ℝ) + 1) / (r : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hrankPos.le]
      have hrightSq :
          (2 * Real.sqrt ((n : ℝ) / (r : ℝ))) ^ 2 =
            4 * ((n : ℝ) / (r : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [hleftSq, hrightSq]
      apply (div_le_iff₀ hrankPos).2
      calc
        2 * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) := by linarith
        _ = 4 * ((n : ℝ) / (r : ℝ)) * (r : ℝ) := by
          field_simp [hrankPos.ne']
    calc
      Real.sqrt (2 * ((n : ℝ) + 1)) * rho / Real.sqrt (r : ℝ) =
          (Real.sqrt (2 * ((n : ℝ) + 1)) / Real.sqrt (r : ℝ)) * rho := by ring
      _ ≤ (2 * Real.sqrt ((n : ℝ) / (r : ℝ))) * rho :=
        mul_le_mul_of_nonneg_right hcoeff hrhoNonneg
      _ = d := by simp [d, paperNormalizedStoppedDisplacement]
  exact hcurveRadius.trans (hdLeOne.trans hrhoFit)

end

end MMNNTrain
