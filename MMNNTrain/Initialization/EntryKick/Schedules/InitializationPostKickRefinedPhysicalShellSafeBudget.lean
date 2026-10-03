import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetSafeBudgetWindowConstraint
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickFiniteDerivativeShellPhysical
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianTangentVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Safe parametrix calibration from a refined physical shell

The coordinatewise full-entry route inserts `n * P` into both the tangent
variation and quadratic chord remainder.  This file separates those two
geometric constants from full entry.  A future probabilistic shell may supply
polylogarithmic constants directly, while the existing deterministic shell is
retained as a coarse specialization.
-/

namespace MMNNTrain

open Set

noncomputable section

namespace RealTrigPolynomial

/-- The manuscript's logarithmic endpoint rate tends to zero for every
strict exponent gap, without spending an extra power on `sqrt(log log n)`. -/
theorem tendsto_logPower_mul_sqrt_logLog
    {p lambda c : ℝ} (hgap : p < lambda) (hc : 0 ≤ c) :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (p - lambda) *
      Real.sqrt (c * Real.log (Real.log (n : ℝ)))) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio :=
    (isLittleO_log_rpow_rpow_atTop (1 / 2) (sub_pos.mpr hgap)).tendsto_div_nhds_zero.comp hlog
  have h := hratio.const_mul (Real.sqrt c)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [hlog.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
  have hpos : 0 ≤ Real.log (n : ℝ) := by linarith
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_mul hc]
  simp only [Real.sqrt_eq_rpow]
  rw [show p - lambda = -(lambda - p) by ring, Real.rpow_neg hpos]
  ring

#print axioms tendsto_logPower_mul_sqrt_logLog

/-- The localized endpoint factor has exactly the manuscript's exponent
`10*K`: eight powers from the squared chord ratio and two from the window. -/
theorem localizedBoundaryContribution_le_logPower
    {ell K lambda c V q : ℝ} (hell : 1 ≤ ell) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hq : 0 ≤ q) (hqUpper : q ≤ 9 * ell ^ (4 * K)) :
    (V + q * V) ^ 2 *
        (320 * ell ^ (2 * K - lambda) * Real.sqrt (c * Real.log ell)) ≤
      32000 * V ^ 2 * ell ^ (10 * K - lambda) * Real.sqrt (c * Real.log ell) := by
  have hellpos : 0 < ell := by linarith
  have hpow : 1 ≤ ell ^ (4 * K) := Real.one_le_rpow hell (by positivity)
  have hsum : V + q * V ≤ 10 * V * ell ^ (4 * K) := by
    nlinarith [mul_le_mul_of_nonneg_right hqUpper hV,
      mul_le_mul_of_nonneg_left hpow hV]
  have hsquare : (V + q * V) ^ 2 ≤ (10 * V * ell ^ (4 * K)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  have hpowers : (ell ^ (4 * K)) ^ 2 * ell ^ (2 * K - lambda) =
      ell ^ (10 * K - lambda) := by
    rw [pow_two, ← Real.rpow_add hellpos, ← Real.rpow_add hellpos]
    congr 1
    ring
  calc
    _ ≤ (10 * V * ell ^ (4 * K)) ^ 2 *
        (320 * ell ^ (2 * K - lambda) * Real.sqrt (c * Real.log ell)) :=
      mul_le_mul_of_nonneg_right hsquare (by positivity)
    _ = _ := by
      calc
        _ = 32000 * V ^ 2 * ((ell ^ (4 * K)) ^ 2 * ell ^ (2 * K - lambda)) *
            Real.sqrt (c * Real.log ell) := by ring
        _ = _ := by rw [hpowers]

/-- At every positive tolerance, the manuscript's endpoint contribution is
eventually within its reserved half-budget, uniformly over the chord ratio. -/
theorem eventually_localizedBoundaryContribution_le_half_budget
    {K lambda c V tolerance : ℝ} (hK : 0 ≤ K) (hgap : 10 * K < lambda)
    (hc : 0 ≤ c) (hV : 0 ≤ V) (htolerance : 0 < tolerance) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ q : ℝ, 0 ≤ q →
      q ≤ 9 * (Real.log (n : ℝ)) ^ (4 * K) →
      (V + q * V) ^ 2 *
          (320 * (Real.log (n : ℝ)) ^ (2 * K - lambda) *
            Real.sqrt (c * Real.log (Real.log (n : ℝ)))) ≤ tolerance ^ 2 / 2 := by
  have hrate := (tendsto_logPower_mul_sqrt_logLog hgap hc).const_mul (32000 * V ^ 2)
  simp only [mul_zero] at hrate
  have hsmall := hrate.eventually (gt_mem_nhds (by positivity : 0 < tolerance ^ 2 / 2))
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hsmall, hlog] with n hn hlog
  intro q hq hqupper
  apply (localizedBoundaryContribution_le_logPower hlog hK hV hq hqupper).trans
  simpa only [Function.comp_apply, mul_assoc] using hn.le

#print axioms localizedBoundaryContribution_le_logPower
#print axioms eventually_localizedBoundaryContribution_le_half_budget

/-- The endpoint budget decays at any prescribed inverse-log square rate
allowed by the strict exponent gap; the log-log factor costs no fixed power. -/
theorem eventually_localizedBoundaryContribution_le_logRate
    {K lambda c V rate tolerance : ℝ} (hK : 0 ≤ K)
    (hgap : 10 * K + 2 * rate < lambda)
    (hc : 0 ≤ c) (hV : 0 ≤ V) (htolerance : 0 < tolerance) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ q : ℝ, 0 ≤ q →
      q ≤ 9 * (Real.log (n : ℝ)) ^ (4 * K) →
      (V + q * V) ^ 2 *
          (320 * (Real.log (n : ℝ)) ^ (2 * K - lambda) *
            Real.sqrt (c * Real.log (Real.log (n : ℝ)))) ≤
        (tolerance * (Real.log (n : ℝ)) ^ (-rate)) ^ 2 / 2 := by
  have hrate := (tendsto_logPower_mul_sqrt_logLog hgap hc).const_mul (32000 * V ^ 2)
  simp only [mul_zero] at hrate
  have hsmall := hrate.eventually (gt_mem_nhds (by positivity : 0 < tolerance ^ 2 / 2))
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hsmall, hlog] with n hn hell
  change 1 ≤ Real.log (n : ℝ) at hell
  have hellpos : 0 < Real.log (n : ℝ) := by linarith
  intro q hq hqupper
  apply (localizedBoundaryContribution_le_logPower hell hK hV hq hqupper).trans
  have hscaled := mul_le_mul_of_nonneg_right hn.le
    (Real.rpow_nonneg hellpos.le (-2 * rate))
  have hpowers : (Real.log (n : ℝ)) ^ (10 * K + 2 * rate - lambda) *
      (Real.log (n : ℝ)) ^ (-2 * rate) =
      (Real.log (n : ℝ)) ^ (10 * K - lambda) := by
    rw [← Real.rpow_add hellpos]
    congr 1
    ring
  have hsquare : ((Real.log (n : ℝ)) ^ (-rate)) ^ 2 =
      (Real.log (n : ℝ)) ^ (-2 * rate) := by
    rw [pow_two, ← Real.rpow_add hellpos]
    congr 1
    ring
  rw [mul_pow, hsquare]
  have hid : (32000 * V ^ 2 *
      ((Real.log (n : ℝ)) ^ (10 * K + 2 * rate - lambda) *
        Real.sqrt (c * Real.log (Real.log (n : ℝ))))) *
      (Real.log (n : ℝ)) ^ (-2 * rate) =
      32000 * V ^ 2 * (Real.log (n : ℝ)) ^ (10 * K - lambda) *
        Real.sqrt (c * Real.log (Real.log (n : ℝ))) := by
    calc
      _ = 32000 * V ^ 2 *
          ((Real.log (n : ℝ)) ^ (10 * K + 2 * rate - lambda) *
            (Real.log (n : ℝ)) ^ (-2 * rate)) *
          Real.sqrt (c * Real.log (Real.log (n : ℝ))) := by ring
      _ = _ := by rw [hpowers]
  rw [hid] at hscaled
  linarith

#print axioms eventually_localizedBoundaryContribution_le_logRate

/-- Physical geometric data needed by the local Gaussian parametrix. -/
def initializationPostFirstKickRefinedPhysicalParametrixShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (lower upper tangentLipschitz remainder : ℝ) : Prop :=
  z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower ∧
    z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖initializationPostFirstKickTangentVector target expansion z y -
          initializationPostFirstKickTangentVector target expansion z x‖ ≤
        tangentLipschitz * |y - x|) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖initializationPostFirstKickHiddenChordTangentRemainder
          target expansion z x y‖ ≤ remainder * (y - x) ^ 2)

/-- The tangent Lipschitz bound already supplies the quadratic remainder,
so the refined shell needs no independent Taylor-remainder premise. -/
theorem initializationPostFirstKickRefinedPhysicalParametrixShell_of_tangentLipschitz
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    {z : InitializationCoordinate n r → ℝ} {lower upper L : ℝ} (hL : 0 ≤ L)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hlip : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖initializationPostFirstKickTangentVector target expansion z y -
          initializationPostFirstKickTangentVector target expansion z x‖ ≤ L * |y - x|) :
    initializationPostFirstKickRefinedPhysicalParametrixShell target expansion z
      lower upper L L := by
  refine ⟨hzLower, hzUpper, hlip, ?_⟩
  intro x hx y hy
  exact norm_initializationPostFirstKickHiddenChordTangentRemainder_le_of_tangentLipschitz
    target expansion z hL hx hy hlip

#print axioms initializationPostFirstKickRefinedPhysicalParametrixShell_of_tangentLipschitz

/-- The existing full-entry physical shell is a coarse instance of the new
interface.  Later refined events can replace only the last two fields. -/
theorem initializationPostFirstKickRefinedPhysicalParametrixShell_of_fullEntry
    {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (target : RealTrigPolynomial) (expansion lower upper : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    initializationPostFirstKickRefinedPhysicalParametrixShell target expansion z
      lower upper
      (Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion))
      (2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) := by
  refine ⟨hzLower, hzUpper, ?_, ?_⟩
  · intro x hx y hy
    exact norm_initializationPostFirstKickTangentVector_sub_le
      B A W H hB hA hW hH z hz target expansion hx hy
  · intro x hx y hy
    exact norm_initializationPostFirstKickHiddenChordTangentRemainder_le_twoSided
      B A W H hB hA hW hH z hz target expansion hx hy

/-- The refined quadratic-remainder field gives the exact chord-square error
needed by the Gaussian comparison, without a coordinatewise envelope. -/
theorem abs_postFirstKickHiddenCurveChordSq_sub_tangent_sq_le_of_refinedShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder : ℝ}
    (hremainder : 0 ≤ remainder)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |postKickHiddenCurveChordSq r
          (hiddenCurve (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion))) x y -
        (y - x) ^ 2 *
          ‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2| ≤
      (remainder * (y - x) ^ 2) *
        (2 * |y - x| *
            ‖initializationPostFirstKickTangentVector target expansion z x‖ +
          remainder * (y - x) ^ 2) := by
  let chord := initializationPostFirstKickHiddenChordVector target expansion z x y
  let tangent := initializationPostFirstKickTangentVector target expansion z x
  let error := initializationPostFirstKickHiddenChordTangentRemainder
    target expansion z x y
  have hdecomp : chord = (y - x) • tangent + error := by
    simpa only [chord, tangent, error] using
      initializationPostFirstKickHiddenChordVector_eq_tangent_add_remainder
        target expansion z x y
  have herror : ‖error‖ ≤ remainder * (y - x) ^ 2 := by
    simpa only [error] using hzShell.2.2.2 x hx y hy
  have hsquare := abs_norm_sq_sub_scaled_tangent_sq_le
    chord tangent error (y - x) remainder hdecomp herror hremainder
  rw [show ‖chord‖ ^ 2 = _ from
    norm_sq_postFirstKickHiddenChordVector target expansion z x y] at hsquare
  simpa only [chord, tangent, error] using hsquare

/-- Weighted nonlinear-kernel comparison driven only by refined-shell
constants. -/
theorem abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_refinedShell
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U u x : ℝ}
    (hlower : 0 ≤ lower) (hupper : 0 ≤ upper)
    (hremainder : 0 ≤ remainder) (hscale : 0 < scale) (hU : 0 ≤ U)
    (hu : |u| ≤ U) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : x + u / scale ∈ Icc (-1 : ℝ) 1)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    |2 * postKickPopulationGaussianCovarianceKernel r
          (hiddenCurve (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion))) x (x + u / scale) -
        postKickPopulationTangentGaussianKernel scale
          (initializationPostFirstKickTangentVector target expansion z x) u| ≤
      postKickPopulationLocalKernelErrorCoefficient r scale remainder upper U * |u| ^ 2 *
        Real.exp (-(
          (‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2 /
            (12 * (r : ℝ) * scale ^ 2)) * u ^ 2)) := by
  let tangent := initializationPostFirstKickTangentVector target expansion z x
  let Theta := hiddenCurve (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval)
      (etaKick n r expansion))
  have htangentUpper : ‖tangent‖ ≤ upper := by
    let k : CompactifiedChordEndpoint := ⟨(x, x), hx, hx⟩
    simpa only [tangent, initializationPostFirstKickTangentVector, k] using hzShell.2.1 k
  have htangentLower : Real.sqrt lower ≤ ‖tangent‖ := by
    dsimp only [tangent]
    exact norm_initializationPostFirstKickTangentVector_ge_of_mem_uniformChordLower
      hlower hzShell.1 hx
  apply abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_chordError
    hr Theta tangent hscale (Real.sqrt_nonneg lower) hremainder hupper hU hu
      htangentLower htangentUpper hcalibration
  simpa only [Theta, tangent, add_sub_cancel_left] using
    abs_postFirstKickHiddenCurveChordSq_sub_tangent_sq_le_of_refinedShell
      target expansion hremainder hzShell hx hy

/-- Window-independent kernel coefficient from the radial Gaussian estimate. -/
def postKickPopulationRadialKernelErrorCoefficient (r : ℕ) (scale remainder : ℝ) : ℝ :=
  (2 * (1 / (6 * (r : ℝ))) * (Real.sqrt ((1 / (6 * (r : ℝ))) / 2))⁻¹) *
    remainder / scale ^ 2

/-- The physical Taylor coefficient loses no rank factor on the normalized
manuscript shell. -/
theorem postKickPopulationRadialKernelErrorCoefficient_normalized
    {r : ℕ} (hr : r ≠ 0) {scale S : ℝ} (hscale : 0 < scale) :
    postKickPopulationRadialKernelErrorCoefficient r scale
      (3 * Real.sqrt (r : ℝ) * scale * S) = Real.sqrt 12 * S / scale := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  dsimp only [postKickPopulationRadialKernelErrorCoefficient]
  rw [show (1 / (6 * (r : ℝ))) / 2 = 1 / (12 * (r : ℝ)) by ring]
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  simp only [one_div, inv_inv]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
  field_simp
  ring_nf
  simp [Real.sq_sqrt hrpos.le, mul_comm]

/-- The normalized physical shell gives the profile variation coefficient
with one shell-size power and no rank or kick-scale factor. -/
theorem postKickPopulationAffineProfileVariationCoefficient_normalized
    {r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    {scale S a b : ℝ} (hscale : 0 < scale) :
    postKickPopulationAffineProfileVariationCoefficient r scale
      (3 * Real.sqrt (r : ℝ) * scale * S)
      (3 * Real.sqrt (r : ℝ) * scale * S) target a b =
      (12 * (|b| * target.lipschitzEnvelope +
        (|a| + |b| * target.coefficientSum)) / Real.sqrt (6 * Real.pi)) * S := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  dsimp only [postKickPopulationAffineProfileVariationCoefficient]
  rw [abs_of_pos hscale, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6 * Real.pi)]
  field_simp
  ring

/-- The uniform profile cap has the same rank-free normalized shell size. -/
theorem postKickPopulationAffineProfileCap_normalized
    {r : ℕ} (hr : r ≠ 0) {scale S V : ℝ} (hscale : 0 < scale) :
    4 * (3 * Real.sqrt (r : ℝ) * scale * S) * V /
      (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale) =
      (12 * V / Real.sqrt (6 * Real.pi)) * S := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6 * Real.pi)]
  field_simp
  ring

#print axioms postKickPopulationRadialKernelErrorCoefficient_normalized
#print axioms postKickPopulationAffineProfileVariationCoefficient_normalized
#print axioms postKickPopulationAffineProfileCap_normalized

/-- The normalized lower and upper chord bounds give exactly the
rank-free ratio used by the localized endpoint calibration. -/
theorem normalizedPhysicalShell_upper_div_sqrt_lower
    {r : ℕ} (hr : r ≠ 0) {scale S : ℝ} (hscale : 0 < scale) (hS : 0 < S) :
    (3 * Real.sqrt (r : ℝ) * scale * S) /
      Real.sqrt ((r : ℝ) * scale ^ 2 / (9 * S ^ 2)) = 9 * S ^ 2 := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg r),
    Real.sqrt_sq hscale.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
    Real.sqrt_sq hS.le]
  norm_num
  field_simp
  ring

#print axioms normalizedPhysicalShell_upper_div_sqrt_lower

/-- A target-dependent constant for the normalized degree-5 local error. -/
def initializationPostFirstKickRadialLocalShellErrorConstant
    (target : RealTrigPolynomial) (a b : ℝ) : ℝ :=
  let c1 := 12 * (|b| * target.lipschitzEnvelope +
    (|a| + |b| * target.coefficientSum)) / Real.sqrt (6 * Real.pi)
  let p := 12 * (|a| + |b| * target.coefficientSum) / Real.sqrt (6 * Real.pi)
  c1 * (Real.sqrt (Real.pi * 432) +
      2 * 432 * Real.sqrt (2 * Real.pi * 432)) +
    Real.sqrt 12 * p * (2 * 432 * Real.sqrt (2 * Real.pi * 432)) +
    c1 * Real.sqrt 12 * (2 * 432 * (Real.sqrt (2 * Real.pi * 432) +
      4 * 432 * Real.sqrt (4 * Real.pi * 432)))

/-- The manuscript's normalized physical shell discharges all moment and
coefficient premises, leaving precisely `S^5/scale` in the local error. -/
theorem postKickPopulationGaussianLocalMomentErrorBound_le_normalizedPhysicalShell
    {r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    {scale S a b : ℝ} (hscale : 0 < scale) (hS : 1 ≤ S)
    (hdominance : S ^ 2 ≤ scale) :
    let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
    let upper := 3 * Real.sqrt (r : ℝ) * scale * S
    postKickPopulationGaussianLocalMomentErrorBound
      (postKickPopulationAffineProfileVariationCoefficient r scale upper upper target a b)
      (postKickPopulationRadialKernelErrorCoefficient r scale upper) scale
      (4 * upper * (|a| + |b| * target.coefficientSum) /
        (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale))
      (lower / (6 * (r : ℝ) * scale ^ 2))
      (lower / (48 * (r : ℝ) * scale ^ 2)) ≤
      initializationPostFirstKickRadialLocalShellErrorConstant target a b * S ^ 5 / scale := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hSpos : 0 < S := by linarith
  have hcoeff := target.coefficientSum_nonneg
  have hLip : 0 ≤ target.lipschitzEnvelope := by
    unfold lipschitzEnvelope
    positivity
  have hq0 : ((r : ℝ) * scale ^ 2 / (9 * S ^ 2)) /
      (6 * (r : ℝ) * scale ^ 2) = 1 / (54 * S ^ 2) := by
    field_simp
    ring
  have hq1 : ((r : ℝ) * scale ^ 2 / (9 * S ^ 2)) /
      (48 * (r : ℝ) * scale ^ 2) = 1 / (432 * S ^ 2) := by
    field_simp
    ring
  dsimp only
  rw [postKickPopulationAffineProfileVariationCoefficient_normalized hr target hscale,
    postKickPopulationRadialKernelErrorCoefficient_normalized hr hscale,
    postKickPopulationAffineProfileCap_normalized hr hscale, hq0, hq1]
  have hInv0 : 1 / (1 / (54 * S ^ 2)) ≤ 432 * S ^ 2 := by
    simp only [one_div, inv_inv]
    nlinarith [sq_nonneg S]
  have hInv1 : 1 / (1 / (432 * S ^ 2)) ≤ 432 * S ^ 2 := by
    simp only [one_div, inv_inv, le_refl]
  dsimp only [initializationPostFirstKickRadialLocalShellErrorConstant]
  exact postKickPopulationGaussianLocalMomentErrorBound_le_of_inverseCoefficient
    hS hscale hdominance (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by positivity) (by positivity) (by positivity)
    le_rfl le_rfl (by rw [abs_of_nonneg (by positivity)]) hInv0 hInv1

#print axioms postKickPopulationGaussianLocalMomentErrorBound_le_normalizedPhysicalShell

/-- The manuscript's window `40*S*sqrt(c*log ell)` turns the normalized
Gaussian tail into `ell^(-c)` times its degree-1 mass. -/
theorem postKickPopulationGaussianTail_le_normalizedWindow
    {ell S c : ℝ} (hell : 1 ≤ ell) (hS : 0 < S) (hc : 0 ≤ c) :
    Real.exp (-((1 / (54 * S ^ 2)) / 2) *
        (40 * S * Real.sqrt (c * Real.log ell)) ^ 2) *
      Real.sqrt (Real.pi / ((1 / (54 * S ^ 2)) / 2)) ≤
      (Real.sqrt (108 * Real.pi) * S) * ell ^ (-c) := by
  have hellpos : 0 < ell := by linarith
  have hlog : 0 ≤ Real.log ell := Real.log_nonneg hell
  have hcLog : 0 ≤ c * Real.log ell := mul_nonneg hc hlog
  have hexponent : -((1 / (54 * S ^ 2)) / 2) *
      (40 * S * Real.sqrt (c * Real.log ell)) ^ 2 =
        -(400 / 27 : ℝ) * c * Real.log ell := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hcLog]
    field_simp
    ring
  have hmass : Real.sqrt (Real.pi / ((1 / (54 * S ^ 2)) / 2)) =
      Real.sqrt (108 * Real.pi) * S := by
    rw [show Real.pi / ((1 / (54 * S ^ 2)) / 2) =
      (108 * Real.pi) * S ^ 2 by field_simp; norm_num]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hS.le]
  rw [hexponent, hmass]
  calc
    _ ≤ Real.exp (Real.log ell * (-c)) * (Real.sqrt (108 * Real.pi) * S) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = _ := by rw [Real.rpow_def_of_pos hellpos]; ring

#print axioms postKickPopulationGaussianTail_le_normalizedWindow

/-- The actual refined shell supplies the sharp weighted kernel estimate;
only the relative Taylor calibration depends on the local window. -/
theorem abs_two_mul_postKickPopulationKernel_sub_tangent_le_radial_of_refinedShell
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (expansion : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U u x : ℝ}
    (hlower : 0 ≤ lower) (hremainder : 0 ≤ remainder) (hscale : 0 < scale)
    (hu : |u| ≤ U) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : x + u / scale ∈ Icc (-1 : ℝ) 1)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder * (U / scale) ≤ Real.sqrt lower / 2) :
    |2 * postKickPopulationGaussianCovarianceKernel r
          (hiddenCurve (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion))) x (x + u / scale) -
        postKickPopulationTangentGaussianKernel scale
          (initializationPostFirstKickTangentVector target expansion z x) u| ≤
      postKickPopulationRadialKernelErrorCoefficient r scale remainder * |u| ^ 2 *
        Real.exp (-((‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2 /
          (48 * (r : ℝ) * scale ^ 2)) * u ^ 2)) := by
  let tangent := initializationPostFirstKickTangentVector target expansion z x
  let Theta := hiddenCurve (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval) (etaKick n r expansion))
  have hR : ‖WithLp.toLp 2 (fun i ↦ Theta (x + u / scale) i - Theta x i) -
      (u / scale) • tangent‖ ≤ remainder * (u / scale) ^ 2 := by
    change ‖initializationPostFirstKickHiddenChordVector target expansion z x
      (x + u / scale) - (u / scale) • tangent‖ ≤ _
    rw [initializationPostFirstKickHiddenChordVector_eq_tangent_add_remainder]
    simpa only [tangent, add_sub_cancel_left] using hzShell.2.2.2 x hx (x + u / scale) hy
  have hlow : Real.sqrt lower ≤ ‖tangent‖ :=
    norm_initializationPostFirstKickTangentVector_ge_of_mem_uniformChordLower
      hlower hzShell.1 hx
  have hdelta : |u / scale| ≤ U / scale := by
    rw [abs_div, abs_of_pos hscale]
    exact div_le_div_of_nonneg_right hu hscale.le
  have hsmall : remainder * |u / scale| ≤ ‖tangent‖ / 2 :=
    (mul_le_mul_of_nonneg_left hdelta hremainder).trans
      (hcalibration.trans (div_le_div_of_nonneg_right hlow (by norm_num)))
  have hrel : remainder * (u / scale) ^ 2 ≤ |u / scale| * ‖tangent‖ / 2 := by
    have h := mul_le_mul_of_nonneg_right hsmall (abs_nonneg (u / scale))
    rw [mul_assoc, ← pow_two, sq_abs] at h
    nlinarith
  have h := abs_postKickGaussianKernel_sub_tangent_le_of_vectorRemainder
    hr Theta tangent scale x u (remainder * (u / scale) ^ 2) hR hrel
  dsimp only at h
  have hexp : -((1 / (6 * (r : ℝ))) / 8) * (u / scale) ^ 2 * ‖tangent‖ ^ 2 =
      -((‖tangent‖ ^ 2 / (48 * (r : ℝ) * scale ^ 2)) * u ^ 2) := by ring
  rw [hexp] at h
  convert h using 1
  unfold postKickPopulationRadialKernelErrorCoefficient
  rw [sq_abs]
  ring

#print axioms abs_two_mul_postKickPopulationKernel_sub_tangent_le_radial_of_refinedShell

/-- Affine profile variation from the actual refined tangent shell. This
estimate is shared by the legacy and sharp radial local integrations. -/
theorem abs_affineParametrixProfile_add_div_sub_le_of_refinedShell
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (expansion : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale u x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hL : 0 ≤ tangentLipschitz)
    (hscale : 0 < scale)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : x + u / scale ∈ Icc (-1 : ℝ) 1) :
    |postKickPopulationGaussianParametrixProfile scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y) (x + u / scale) -
        postKickPopulationGaussianParametrixProfile scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y) x| ≤
      postKickPopulationAffineProfileVariationCoefficient r scale upper tangentLipschitz
        target a b * |u| / scale := by
  have hne y (hy : y ∈ Icc (-1 : ℝ) 1) :=
    initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower hlower hzShell.1 hy
  have hnorm y (hy : y ∈ Icc (-1 : ℝ) 1) :
      ‖initializationPostFirstKickTangentVector target expansion z y‖ ≤ upper := by
    exact hzShell.2.1 ⟨(y, y), hy, hy⟩
  have h := abs_postKickPopulationGaussianParametrixProfile_affineTarget_sub_le
    hr hscale.ne' (initializationPostFirstKickTangentVector target expansion z)
    target a b x (x + u / scale) upper tangentLipschitz
    (hne x hx) (hne _ hy) hupper hL (hnorm x hx) (hnorm _ hy)
    (hzShell.2.2.1 x hx _ hy)
  rw [show x + u / scale - x = u / scale by ring, abs_div, abs_of_pos hscale] at h
  dsimp only [postKickPopulationAffineProfileVariationCoefficient]
  rw [abs_of_pos hscale]
  simpa only [div_eq_mul_inv, mul_assoc] using h

#print axioms abs_affineParametrixProfile_add_div_sub_le_of_refinedShell

/-- The actual local affine-profile integral with the sharp radial kernel
coefficient. All integration and Gaussian moments are reused. -/
theorem abs_integral_postKickPopulation_local_affineProfile_error_le_radialScalar
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (expansion : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hL : 0 ≤ tangentLipschitz) (hM : 0 ≤ remainder) (hscale : 0 < scale)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hleft : U / scale ≤ x + 1)
    (hright : U / scale ≤ 1 - x)
    (hcalibration : remainder * (U / scale) ≤ Real.sqrt lower / 2) :
    let Theta := initializationPostFirstKickHiddenCurveContinuousMap target expansion z
    let tangent := initializationPostFirstKickTangentVector target expansion z
    let p := postKickPopulationGaussianParametrixProfile scale tangent
      (fun y ↦ a + b * target.eval y)
    let C1 := postKickPopulationAffineProfileVariationCoefficient
      r scale upper tangentLipschitz target a b
    let C2 := postKickPopulationRadialKernelErrorCoefficient r scale remainder
    |∫ u, (2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
        p (x + u / scale) - postKickPopulationTangentGaussianKernel scale (tangent x) u * p x)
        ∂(MeasureTheory.volume.restrict (Icc (-U) U))| ≤
      postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale (p x)
        (‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2))
        (‖tangent x‖ ^ 2 / (48 * (r : ℝ) * scale ^ 2)) := by
  dsimp only
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hne := initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
    hlower hzShell.1 hx
  have hnorm : 0 < ‖initializationPostFirstKickTangentVector target expansion z x‖ :=
    norm_pos_iff.mpr hne
  have hy (u : ℝ) (hu : |u| ≤ U) : x + u / scale ∈ Icc (-1 : ℝ) 1 := by
    have hlow := div_le_div_of_nonneg_right (abs_le.mp hu).1 hscale.le
    rw [neg_div] at hlow
    have hhigh := div_le_div_of_nonneg_right (abs_le.mp hu).2 hscale.le
    constructor <;> linarith
  apply abs_integral_kernel_profile_error_le_scalar_of_weighted_bounds
    _ _ _ _ _ _ _ _ _ hscale
    (postKickPopulationAffineProfileVariationCoefficient_nonneg
      hr hscale.ne' hupper hL target a b)
    (by dsimp [postKickPopulationRadialKernelErrorCoefficient]; positivity)
    (by positivity) (by positivity)
  · intro u hu
    simpa only [postKickPopulationTangentGaussianKernel,
      initializationPostFirstKickHiddenCurveContinuousMap, ContinuousMap.coe_mk, neg_mul] using
      abs_two_mul_postKickPopulationKernel_sub_tangent_le_radial_of_refinedShell
      hr target expansion hlower.le hM hscale hu hx (hy u hu) hzShell hcalibration
  · intro u hu
    exact abs_affineParametrixProfile_add_div_sub_le_of_refinedShell
      hr target expansion hlower hupper hL hscale hzShell hx (hy u hu)

#print axioms abs_integral_postKickPopulation_local_affineProfile_error_le_radialScalar

/-- Uniform sharp scalar local error for the literal hard-cutoff candidate.
The lower chord floor removes all source-point dependence from the moments. -/
theorem abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_radialUniformScalar
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (expansion d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hL : 0 ≤ tangentLipschitz) (hM : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hxInterior : x ∈ Icc (-1 + 2 * d) (1 - 2 * d)) (hwindow : U / scale ≤ d)
    (hcalibration : remainder * (U / scale) ≤ Real.sqrt lower / 2) :
    let Theta := initializationPostFirstKickHiddenCurveContinuousMap target expansion z
    let tangent := initializationPostFirstKickTangentVector target expansion z
    let p := postKickPopulationGaussianHardCutoffProfile d scale tangent
      (fun y ↦ a + b * target.eval y)
    let C1 := postKickPopulationAffineProfileVariationCoefficient
      r scale upper tangentLipschitz target a b
    let C2 := postKickPopulationRadialKernelErrorCoefficient r scale remainder
    let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
      (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
    |∫ u, (2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
        p (x + u / scale) - postKickPopulationTangentGaussianKernel scale (tangent x) u * p x)
        ∂(MeasureTheory.volume.restrict (Icc (-U) U))| ≤
      postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale P
        (lower / (6 * (r : ℝ) * scale ^ 2))
        (lower / (48 * (r : ℝ) * scale ^ 2)) := by
  dsimp only
  have hd : 0 ≤ d := (div_nonneg hU hscale.le).trans hwindow
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hxInterior.1, hxInterior.2]
  have hleft : U / scale ≤ x + 1 := by linarith [hxInterior.1]
  have hright : U / scale ≤ 1 - x := by linarith [hxInterior.2]
  rw [integral_local_hardCutoffProfile_error_eq_uncut
    _ _ d scale U x _ _ hscale hU hxInterior hwindow]
  have hmain := abs_integral_postKickPopulation_local_affineProfile_error_le_radialScalar
    (a := a) (b := b) hr target expansion hlower hupper hL hM hscale
    hzShell hx hleft hright hcalibration
  dsimp only at hmain
  apply hmain.trans
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hnorm := norm_initializationPostFirstKickTangentVector_ge_of_mem_uniformChordLower
    hlower.le hzShell.1 hx
  have hnormSq : lower ≤ ‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg lower) hnorm 2
    simpa only [Real.sq_sqrt hlower.le] using h
  have hC1 := postKickPopulationAffineProfileVariationCoefficient_nonneg
    hr hscale.ne' hupper hL target a b
  have hC2 : 0 ≤ postKickPopulationRadialKernelErrorCoefficient r scale remainder := by
    dsimp [postKickPopulationRadialKernelErrorCoefficient]
    positivity
  have hP := abs_initializationPostFirstKick_affineTargetParametrixProfile_le
    (a := a) (b := b) hr target expansion hlower hupper hscale hzShell.1 hzShell.2.1 hx
  have hnormSqPos : 0 < ‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2 :=
    hlower.trans_le hnormSq
  apply (postKickPopulationGaussianLocalMomentErrorBound_mono_profile hC2 (by positivity) hP).trans
  apply postKickPopulationGaussianLocalMomentErrorBound_mono_coefficients
    hC1 hC2 hscale (by positivity) (by positivity)
  · exact div_le_div_of_nonneg_right hnormSq (by positivity)
  · exact div_le_div_of_nonneg_right hnormSq (by positivity)

#print axioms
  abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_radialUniformScalar

/-- The local-window affine-profile estimate with both derivative constants
supplied by the refined physical shell. -/
theorem abs_integral_postKickPopulation_local_affineProfile_error_le_of_refinedShell
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hx : x ∈ Icc (-1 : ℝ) 1)
    (hleft : U / scale ≤ x + 1) (hright : U / scale ≤ 1 - x)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    let tangent : ℝ → EuclideanSpace ℝ (Fin r) :=
      initializationPostFirstKickTangentVector target expansion z
    let Theta : ℝ → Fin r → ℝ :=
      hiddenCurve (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion))
    let C1 := postKickPopulationAffineProfileVariationCoefficient
      r scale upper tangentLipschitz target a b
    let C2 := postKickPopulationLocalKernelErrorCoefficient
      r scale remainder upper U
    let K : ℝ → ℝ := fun u ↦
      2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
    let G0 : ℝ → ℝ :=
      postKickPopulationTangentGaussianKernel scale (tangent x)
    let G1 : ℝ → ℝ := fun u ↦ Real.exp (-((‖tangent x‖ ^ 2 /
      (12 * (r : ℝ) * scale ^ 2)) * u ^ 2))
    let p : ℝ → ℝ := fun u ↦
      postKickPopulationGaussianParametrixProfile scale tangent
        (fun y ↦ a + b * target.eval y) (x + u / scale)
    let p0 := postKickPopulationGaussianParametrixProfile scale tangent
      (fun y ↦ a + b * target.eval y) x
    |∫ u, (K u * p u - G0 u * p0) ∂(MeasureTheory.volume.restrict (Icc (-U) U))| ≤
      (C1 / scale) *
          (∫ u, |u| * G0 u ∂(MeasureTheory.volume.restrict (Icc (-U) U))) +
        (C2 * |p0|) *
          (∫ u, |u| ^ 2 * G1 u ∂(MeasureTheory.volume.restrict (Icc (-U) U))) +
        (C1 * C2 / scale) *
          (∫ u, |u| ^ 3 * G1 u ∂(MeasureTheory.volume.restrict (Icc (-U) U))) := by
  dsimp only
  let tangent : ℝ → EuclideanSpace ℝ (Fin r) :=
    initializationPostFirstKickTangentVector target expansion z
  let Theta : ℝ → Fin r → ℝ :=
    hiddenCurve (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval)
        (etaKick n r expansion))
  let C1 := postKickPopulationAffineProfileVariationCoefficient
    r scale upper tangentLipschitz target a b
  let C2 := postKickPopulationLocalKernelErrorCoefficient r scale remainder upper U
  let K : ℝ → ℝ := fun u ↦
    2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
  let G0 : ℝ → ℝ := postKickPopulationTangentGaussianKernel scale (tangent x)
  let G1 : ℝ → ℝ := fun u ↦ Real.exp (-((‖tangent x‖ ^ 2 /
    (12 * (r : ℝ) * scale ^ 2)) * u ^ 2))
  let p : ℝ → ℝ := fun u ↦ postKickPopulationGaussianParametrixProfile
    scale tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
  let p0 := postKickPopulationGaussianParametrixProfile scale tangent
    (fun y ↦ a + b * target.eval y) x
  have hscale0 : scale ≠ 0 := hscale.ne'
  have hC1 : 0 ≤ C1 :=
    postKickPopulationAffineProfileVariationCoefficient_nonneg
      hr hscale0 hupper htangentLipschitz target a b
  have hC2 : 0 ≤ C2 :=
    postKickPopulationLocalKernelErrorCoefficient_nonneg
      hr hscale hremainder hupper hU
  have hy_of_window (u : ℝ) (hu : |u| ≤ U) :
      x + u / scale ∈ Icc (-1 : ℝ) 1 := by
    have hulower : -U ≤ u := (abs_le.mp hu).1
    have huupper : u ≤ U := (abs_le.mp hu).2
    have hulowerDiv : -(U / scale) ≤ u / scale := by
      calc
        -(U / scale) = (-U) / scale := by ring
        _ ≤ u / scale := div_le_div_of_nonneg_right hulower hscale.le
    have huupperDiv : u / scale ≤ U / scale :=
      div_le_div_of_nonneg_right huupper hscale.le
    constructor <;> linarith
  have htangent_ne (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : tangent y ≠ 0 := by
    dsimp only [tangent]
    exact initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hzShell.1 hy
  have htangent_norm_le (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      ‖tangent y‖ ≤ upper := by
    let k : CompactifiedChordEndpoint := ⟨(y, y), hy, hy⟩
    simpa only [tangent, initializationPostFirstKickTangentVector, k] using
      hzShell.2.1 k
  have hG0 : ∀ u, |u| ≤ U → 0 ≤ G0 u := by
    intro u _
    dsimp only [G0]
    unfold postKickPopulationTangentGaussianKernel
    positivity
  have hG1 : ∀ u, |u| ≤ U → 0 ≤ G1 u := by
    intro u _
    dsimp only [G1]
    positivity
  have hkernel : ∀ u, |u| ≤ U →
      |K u - G0 u| ≤ C2 * |u| ^ 2 * G1 u := by
    intro u hu
    have hy := hy_of_window u hu
    dsimp only [K, G0, G1, C2, Theta, tangent]
    exact abs_two_mul_postKickPopulationKernel_sub_tangent_le_weighted_of_refinedShell
      hr target expansion hlower.le hupper hremainder hscale hU hu hx hy
      hzShell hcalibration
  have hprofile : ∀ u, |u| ≤ U →
      |p u - p0| ≤ C1 * |u| / scale := by
    intro u hu
    have hy := hy_of_window u hu
    exact abs_affineParametrixProfile_add_div_sub_le_of_refinedShell
      hr target expansion hlower hupper htangentLipschitz hscale hzShell hx hy
  let a0 := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
  let a1 := ‖tangent x‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)
  have ha0 : 0 < a0 := by
    dsimp only [a0]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (htangent_ne x hx))) (by positivity)
  have ha1 : 0 < a1 := by
    dsimp only [a1]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (htangent_ne x hx))) (by positivity)
  apply abs_integral_kernel_profile_local_error_le_twoWeight_gaussian_moments
    K G0 G1 p p0 C1 C2 scale U hscale hC1 hC2 hG0 hG1 hkernel hprofile
  · simpa only [G0, postKickPopulationTangentGaussianKernel, a0] using
      (integrable_abs_mul_exp_neg_mul_sq ha0).mono_measure
        (MeasureTheory.Measure.restrict_le_self :
          MeasureTheory.volume.restrict (Icc (-U) U) ≤ MeasureTheory.volume)
  · simpa only [G1, a1, sq_abs, neg_mul] using
      (integrable_sq_mul_exp_neg_mul_sq ha1).mono_measure
        (MeasureTheory.Measure.restrict_le_self :
          MeasureTheory.volume.restrict (Icc (-U) U) ≤ MeasureTheory.volume)
  · simpa only [G1, a1, neg_mul] using
      (integrable_abs_pow_three_mul_exp_neg_mul_sq ha1).mono_measure
        (MeasureTheory.Measure.restrict_le_self :
          MeasureTheory.volume.restrict (Icc (-U) U) ≤ MeasureTheory.volume)

/-- The refined local estimate after inserting the literal hard cutoff. -/
theorem abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_of_refinedShell
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hxInterior : x ∈ Icc (-1 + 2 * d) (1 - 2 * d))
    (hwindow : U / scale ≤ d)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    let tangent := initializationPostFirstKickTangentVector target expansion z
    let Theta := hiddenCurve (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) (etaKick n r expansion))
    let C1 := postKickPopulationAffineProfileVariationCoefficient
      r scale upper tangentLipschitz target a b
    let C2 := postKickPopulationLocalKernelErrorCoefficient r scale remainder upper U
    let K : ℝ → ℝ := fun u ↦
      2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
    let G0 := postKickPopulationTangentGaussianKernel scale (tangent x)
    let G1 : ℝ → ℝ := fun u ↦ Real.exp (-((‖tangent x‖ ^ 2 /
      (12 * (r : ℝ) * scale ^ 2)) * u ^ 2))
    let p : ℝ → ℝ := fun u ↦ postKickPopulationGaussianHardCutoffProfile d scale
      tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
    let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent
      (fun y ↦ a + b * target.eval y) x
    |∫ u, (K u * p u - G0 u * p0)
        ∂(MeasureTheory.volume.restrict (Icc (-U) U))| ≤
      (C1 / scale) * (∫ u, |u| * G0 u
        ∂(MeasureTheory.volume.restrict (Icc (-U) U))) +
      (C2 * |p0|) * (∫ u, |u| ^ 2 * G1 u
        ∂(MeasureTheory.volume.restrict (Icc (-U) U))) +
      (C1 * C2 / scale) * (∫ u, |u| ^ 3 * G1 u
        ∂(MeasureTheory.volume.restrict (Icc (-U) U))) := by
  dsimp only
  let tangent := initializationPostFirstKickTangentVector target expansion z
  let Theta := hiddenCurve (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval) (etaKick n r expansion))
  let C1 := postKickPopulationAffineProfileVariationCoefficient
    r scale upper tangentLipschitz target a b
  let C2 := postKickPopulationLocalKernelErrorCoefficient r scale remainder upper U
  let K : ℝ → ℝ := fun u ↦
    2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
  let G0 := postKickPopulationTangentGaussianKernel scale (tangent x)
  let G1 : ℝ → ℝ := fun u ↦ Real.exp (-((‖tangent x‖ ^ 2 /
    (12 * (r : ℝ) * scale ^ 2)) * u ^ 2))
  let p : ℝ → ℝ := fun u ↦ postKickPopulationGaussianHardCutoffProfile d scale
    tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
  let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent
    (fun y ↦ a + b * target.eval y) x
  let q : ℝ → ℝ := fun u ↦ postKickPopulationGaussianParametrixProfile scale
    tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
  let q0 := postKickPopulationGaussianParametrixProfile scale tangent
    (fun y ↦ a + b * target.eval y) x
  have hd : 0 ≤ d := (div_nonneg hU hscale.le).trans hwindow
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hxInterior.1, hxInterior.2]
  have hleft : U / scale ≤ x + 1 := by linarith [hxInterior.1, hwindow, hd]
  have hright : U / scale ≤ 1 - x := by linarith [hxInterior.2, hwindow, hd]
  have hp0 : p0 = q0 := by
    simpa only [p0, q0, zero_div, add_zero] using
      (postKickPopulationGaussianHardCutoffProfile_add_div_eq
        (r := r) (d := d) (scale := scale) (U := U) (x := x) (u := 0)
        (tangent := tangent) (v := fun y ↦ a + b * target.eval y)
        hscale hxInterior (by simpa using hU) hwindow)
  have hp0Literal :
      postKickPopulationGaussianHardCutoffProfile d scale tangent
          (fun y ↦ a + b * target.eval y) x =
        postKickPopulationGaussianParametrixProfile scale tangent
          (fun y ↦ a + b * target.eval y) x := by
    simpa only [p0, q0] using hp0
  have hintegral :
      (∫ u, (K u * p u - G0 u * p0)
        ∂(MeasureTheory.volume.restrict (Icc (-U) U))) =
      ∫ u, (K u * q u - G0 u * q0)
        ∂(MeasureTheory.volume.restrict (Icc (-U) U)) := by
    exact integral_local_hardCutoffProfile_error_eq_uncut
      K G0 d scale U x tangent (fun y ↦ a + b * target.eval y)
      hscale hU hxInterior hwindow
  have hmain :=
    abs_integral_postKickPopulation_local_affineProfile_error_le_of_refinedShell
      (a := a) (b := b) hr target expansion hlower hupper htangentLipschitz
      hremainder hscale hU hzShell hx hleft hright hcalibration
  dsimp only at hmain
  change |(∫ u, (K u * p u - G0 u * p0)
    ∂(MeasureTheory.volume.restrict (Icc (-U) U)))| ≤ _
  rw [hintegral, hp0Literal]
  simpa only [tangent, Theta, C1, C2, K, G0, G1, q, q0] using hmain

/-- Uniform scalar version of the refined hard-cutoff local estimate. -/
theorem abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_uniformScalar_of_refinedShell
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hxInterior : x ∈ Icc (-1 + 2 * d) (1 - 2 * d))
    (hwindow : U / scale ≤ d)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    let tangent := initializationPostFirstKickTangentVector target expansion z
    let Theta := hiddenCurve (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) (etaKick n r expansion))
    let C1 := postKickPopulationAffineProfileVariationCoefficient
      r scale upper tangentLipschitz target a b
    let C2 := postKickPopulationLocalKernelErrorCoefficient r scale remainder upper U
    let K : ℝ → ℝ := fun u ↦
      2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
    let p : ℝ → ℝ := fun u ↦ postKickPopulationGaussianHardCutoffProfile d scale
      tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
    let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent
      (fun y ↦ a + b * target.eval y) x
    let q0 := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
    let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
    let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
    |∫ u, (K u * p u - Real.exp (-q0 * u ^ 2) * p0)
        ∂(MeasureTheory.volume.restrict (Icc (-U) U))| ≤
      postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale p0 a0 a1 := by
  dsimp only
  let tangent := initializationPostFirstKickTangentVector target expansion z
  let Theta := hiddenCurve (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval) (etaKick n r expansion))
  let C1 := postKickPopulationAffineProfileVariationCoefficient
    r scale upper tangentLipschitz target a b
  let C2 := postKickPopulationLocalKernelErrorCoefficient r scale remainder upper U
  let K : ℝ → ℝ := fun u ↦
    2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
  let p : ℝ → ℝ := fun u ↦ postKickPopulationGaussianHardCutoffProfile d scale
    tangent (fun y ↦ a + b * target.eval y) (x + u / scale)
  let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent
    (fun y ↦ a + b * target.eval y) x
  let q0 := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
  let q1 := ‖tangent x‖ ^ 2 / (12 * (r : ℝ) * scale ^ 2)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
  have hd : 0 ≤ d := (div_nonneg hU hscale.le).trans hwindow
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hxInterior.1, hxInterior.2, hd]
  have hnorm := norm_initializationPostFirstKickTangentVector_ge_of_mem_uniformChordLower
    hlower.le hzShell.1 hx
  have hnormSq : lower ≤ ‖tangent x‖ ^ 2 := by
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg lower)
      (norm_nonneg (initializationPostFirstKickTangentVector target expansion z x))).mpr hnorm
    dsimp only [tangent]
    simpa only [Real.sq_sqrt hlower.le] using hs
  have ha0 : 0 < a0 := by dsimp only [a0]; positivity
  have ha1 : 0 < a1 := by dsimp only [a1]; positivity
  have ha0q0 : a0 ≤ q0 := by
    dsimp only [a0, q0]
    exact div_le_div_of_nonneg_right hnormSq (by positivity)
  have ha1q1 : a1 ≤ q1 := by
    dsimp only [a1, q1]
    exact div_le_div_of_nonneg_right hnormSq (by positivity)
  have hC1 : 0 ≤ C1 :=
    postKickPopulationAffineProfileVariationCoefficient_nonneg
      hr hscale.ne' hupper htangentLipschitz target a b
  have hC2 : 0 ≤ C2 :=
    postKickPopulationLocalKernelErrorCoefficient_nonneg
      hr hscale hremainder hupper hU
  have hfirst := integral_restrict_abs_mul_exp_neg_mul_sq_le_of_coeff_le
    ha0 ha0q0 (U := U)
  have hsecond := integral_restrict_sq_mul_exp_neg_mul_sq_le_of_coeff_le
    ha1 ha1q1 (U := U)
  have hthird := integral_restrict_abs_pow_three_mul_exp_neg_mul_sq_le_of_coeff_le
    ha1 ha1q1 (U := U)
  have hlocal :=
    abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_of_refinedShell
      (a := a) (b := b) hr target expansion d hlower hupper htangentLipschitz
      hremainder hscale hU hzShell hxInterior hwindow hcalibration
  dsimp only at hlocal
  change |(∫ u, (K u * p u - Real.exp (-q0 * u ^ 2) * p0)
    ∂(MeasureTheory.volume.restrict (Icc (-U) U)))| ≤ _
  calc
    _ ≤ (C1 / scale) * (∫ u, |u| * Real.exp (-q0 * u ^ 2)
          ∂(MeasureTheory.volume.restrict (Icc (-U) U))) +
        (C2 * |p0|) * (∫ u, |u| ^ 2 * Real.exp (-q1 * u ^ 2)
          ∂(MeasureTheory.volume.restrict (Icc (-U) U))) +
        (C1 * C2 / scale) * (∫ u, |u| ^ 3 * Real.exp (-q1 * u ^ 2)
          ∂(MeasureTheory.volume.restrict (Icc (-U) U))) := by
      simpa only [tangent, Theta, C1, C2, K, p, p0, q0, q1,
        postKickPopulationTangentGaussianKernel, neg_mul] using hlocal
    _ ≤ postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale p0 a0 a1 := by
      unfold postKickPopulationGaussianLocalMomentErrorBound
      gcongr

/-- Shared assembly of a proved local error and the two existing Gaussian
tails. The kernel comparison may be coarse or sharp radial. -/
theorem abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_of_localBound
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U x a b localError : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hxInterior : x ∈ Icc (-1 + 2 * d) (1 - 2 * d))
    (hwindow : U / scale ≤ d)
    (hlocalIntegral : |∫ u, (initializationPostFirstKickAffineHardCutoffRescaledIntegrand
        target expansion z d scale a b x u -
        postKickPopulationTangentGaussianKernel scale
          (initializationPostFirstKickTangentVector target expansion z x) u *
        postKickPopulationGaussianHardCutoffProfile d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y) x)
        ∂(MeasureTheory.volume.restrict (Icc (-U) U))| ≤ localError) :
    let Theta := initializationPostFirstKickHiddenCurveContinuousMap
      (r := r) target expansion z
    let tangent := initializationPostFirstKickTangentVector target expansion z
    let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
    let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
      (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
    let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
    let tail := Real.exp (-(a0 / 2) * U ^ 2) *
      Real.sqrt (Real.pi / (a0 / 2))
    |postKickPopulationParametrixDefect r Theta v
        (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x| ≤
      (1 / 4 : ℝ) * (localError + P * tail + P * tail) := by
  dsimp only
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let tangent := initializationPostFirstKickTangentVector target expansion z
  let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
  let p0 := postKickPopulationGaussianHardCutoffProfile d scale tangent v x
  let q0 := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
  let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
    (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let tail := Real.exp (-(a0 / 2) * U ^ 2) * Real.sqrt (Real.pi / (a0 / 2))
  let F := initializationPostFirstKickAffineHardCutoffRescaledIntegrand
    target expansion z d scale a b x
  let G : ℝ → ℝ := fun u ↦
    postKickPopulationTangentGaussianKernel scale (tangent x) u *
      postKickPopulationGaussianParametrixProfile scale tangent v x
  let nonlinearLocal := ∫ u in Icc (-U) U, F u
  let nonlinearTail := (∫ u in scale * (-1 - x)..(-U), F u) +
    ∫ u in U..scale * (1 - x), F u
  let tangentLocal := ∫ u in Icc (-U) U, G u
  let tangentTail := ∫ u in gaussianTwoSidedTailSet U, G u
  have hd : 0 ≤ d := (div_nonneg hU hscale.le).trans hwindow
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hxInterior.1, hxInterior.2, hd]
  have hleft : U / scale ≤ x + 1 := by linarith [hxInterior.1, hwindow, hd]
  have hright : U / scale ≤ 1 - x := by linarith [hxInterior.2, hwindow, hd]
  have htangent : tangent x ≠ 0 :=
    initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hzShell.1 hx
  have hTheta : (Theta : ℝ → Fin r → ℝ) = hiddenCurve (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) (etaKick n r expansion)) := rfl
  have hp0 : p0 = postKickPopulationGaussianParametrixProfile scale tangent v x := by
    simpa only [p0, v, zero_div, add_zero] using
      (postKickPopulationGaussianHardCutoffProfile_add_div_eq
        (r := r) (d := d) (scale := scale) (U := U) (x := x) (u := 0)
        (tangent := tangent) (v := v) hscale hxInterior
        (by simpa using hU) hwindow)
  have haction :
      postKickPopulationGaussianCovarianceAction r Theta
          (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x =
        (1 / 4 : ℝ) * (nonlinearLocal + nonlinearTail) := by
    have h := initializationPostFirstKick_affineHardCutoffAction_eq_local_add_tails
      hr target expansion hlower hupper hscale hU hd hzShell.1 hzShell.2.1
      (x := x) (U := U) (d := d) (scale := scale) (a := a) (b := b)
    simpa only [Theta, tangent, v, F, nonlinearLocal, nonlinearTail] using h
  have hreference : v x = (1 / 4 : ℝ) * (tangentLocal + tangentTail) := by
    have h := affineTarget_eq_one_fourth_tangentGaussian_local_add_tail
      hr hscale.ne' hU target tangent htangent
      (x := x) (U := U) (scale := scale) (a := a) (b := b)
    simpa only [v, G, tangentLocal, tangentTail] using h
  have hlocal : |nonlinearLocal - tangentLocal| ≤
      localError := by
    have hq0 : 0 < q0 := by
      dsimp only [q0]
      exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr htangent)) (by positivity)
    have hFint : MeasureTheory.IntegrableOn F (Icc (-U) U) MeasureTheory.volume := by
      apply MeasureTheory.IntegrableOn.of_bound isCompact_Icc.measure_lt_top
        ((measurable_initializationPostFirstKickAffineHardCutoffRescaledIntegrand
          target expansion z d scale a b x).aestronglyMeasurable.restrict) P
      filter_upwards with u
      rw [Real.norm_eq_abs]
      exact abs_initializationPostFirstKickAffineHardCutoffRescaledIntegrand_le
        hr target expansion hlower hupper hscale hd hzShell.1 hzShell.2.1 u
    have hGint : MeasureTheory.IntegrableOn G (Icc (-U) U) MeasureTheory.volume := by
      apply MeasureTheory.Integrable.integrableOn
      dsimp only [G, postKickPopulationTangentGaussianKernel, q0]
      exact (integrable_exp_neg_mul_sq hq0).mul_const _
    dsimp only [nonlinearLocal, tangentLocal]
    rw [← MeasureTheory.integral_sub hFint hGint]
    dsimp only [F, G]
    rw [← hp0]
    exact hlocalIntegral
  have hnonlinearTail : |nonlinearTail| ≤ P * tail := by
    have h :=
      abs_initializationPostFirstKick_nonlinearRescaledAffineHardCutoffProfile_tails_le
        hr target expansion hlower hupper hscale hU hzShell.1 hzShell.2.1
        hx hleft hright (d := d) (x := x) (U := U) (scale := scale)
        (a := a) (b := b)
    dsimp only [nonlinearTail, F,
      initializationPostFirstKickAffineHardCutoffRescaledIntegrand]
    rw [hTheta]
    simpa only [tangent, v, P, a0, tail] using h
  have htangentTail : |tangentTail| ≤ P * tail := by
    have h :=
      abs_integral_initializationPostFirstKick_tangentGaussian_mul_affineProfile_tail_le_uniform
        hr target expansion hlower hupper hscale hU hzShell.1 hzShell.2.1 hx
        (x := x) (U := U) (scale := scale) (a := a) (b := b)
    simpa only [tangent, v, G, tangentTail, P, a0, tail] using h
  unfold postKickPopulationParametrixDefect
  exact abs_sub_le_one_fourth_local_add_tails haction hreference hlocal
    hnonlinearTail htangentTail

/-- Refined-shell pointwise interior defect bound. -/
theorem abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_of_refinedShell
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hxInterior : x ∈ Icc (-1 + 2 * d) (1 - 2 * d))
    (hwindow : U / scale ≤ d)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    let Theta := initializationPostFirstKickHiddenCurveContinuousMap
      (r := r) target expansion z
    let tangent := initializationPostFirstKickTangentVector target expansion z
    let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
    let C1 := postKickPopulationAffineProfileVariationCoefficient
      r scale upper tangentLipschitz target a b
    let C2 := postKickPopulationLocalKernelErrorCoefficient r scale remainder upper U
    let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
      (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
    let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
    let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
    let tail := Real.exp (-(a0 / 2) * U ^ 2) *
      Real.sqrt (Real.pi / (a0 / 2))
    |postKickPopulationParametrixDefect r Theta v
        (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x| ≤
      (1 / 4 : ℝ) * (postKickPopulationGaussianLocalMomentErrorBound
        C1 C2 scale P a0 a1 + P * tail + P * tail) := by
  dsimp only
  apply abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_of_localBound
    hr target expansion d hlower hupper hscale hU hzShell hxInterior hwindow
  have hd : 0 ≤ d := (div_nonneg hU hscale.le).trans hwindow
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hlocal :=
    abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_uniformScalar_of_refinedShell
      (a := a) (b := b) hr target expansion d hlower hupper htangentLipschitz
      hremainder hscale hU hzShell hxInterior hwindow hcalibration
  dsimp only at hlocal
  dsimp only [initializationPostFirstKickAffineHardCutoffRescaledIntegrand,
    initializationPostFirstKickHiddenCurveContinuousMap, ContinuousMap.coe_mk]
  apply hlocal.trans
  apply postKickPopulationGaussianLocalMomentErrorBound_mono_profile
    (postKickPopulationLocalKernelErrorCoefficient_nonneg hr hscale hremainder hupper hU)
    (by positivity)
  exact abs_initializationPostFirstKick_affineTargetHardCutoffProfile_le
    hr target expansion hlower hupper hscale hd hzShell.1 hzShell.2.1 x

/-- Sharp radial interior contribution, including both existing Gaussian tails. -/
def initializationPostFirstKickRadialAffineHardCutoffInteriorError
    (r : ℕ) (target : RealTrigPolynomial)
    (lower upper tangentLipschitz remainder scale U a b : ℝ) : ℝ :=
  let C1 := postKickPopulationAffineProfileVariationCoefficient
    r scale upper tangentLipschitz target a b
  let C2 := postKickPopulationRadialKernelErrorCoefficient r scale remainder
  let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
    (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let a1 := lower / (48 * (r : ℝ) * scale ^ 2)
  let tail := Real.exp (-(a0 / 2) * U ^ 2) * Real.sqrt (Real.pi / (a0 / 2))
  (1 / 4 : ℝ) *
    (postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale P a0 a1 + P * tail + P * tail)

/-- All components of the radial interior error are nonnegative. -/
theorem initializationPostFirstKickRadialAffineHardCutoffInteriorError_nonneg
    {r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    {lower upper tangentLipschitz remainder scale U a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hL : 0 ≤ tangentLipschitz) (hM : 0 ≤ remainder) (hscale : 0 < scale) :
    0 ≤ initializationPostFirstKickRadialAffineHardCutoffInteriorError
      r target lower upper tangentLipschitz remainder scale U a b := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hC1 := postKickPopulationAffineProfileVariationCoefficient_nonneg
    hr hscale.ne' hupper hL target a b
  have hC2 : 0 ≤ postKickPopulationRadialKernelErrorCoefficient r scale remainder := by
    dsimp [postKickPopulationRadialKernelErrorCoefficient]
    positivity
  have hcoeff := target.coefficientSum_nonneg
  dsimp only [initializationPostFirstKickRadialAffineHardCutoffInteriorError,
    postKickPopulationGaussianLocalMomentErrorBound]
  positivity

/-- The complete normalized scalar interior error has the degree-5 local
charge and the explicitly calibrated Gaussian tail charge. -/
theorem initializationPostFirstKickRadialAffineHardCutoffInteriorError_le_normalizedShell
    {r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    {scale S ell c a b : ℝ} (hscale : 0 < scale) (hS : 1 ≤ S)
    (hdominance : S ^ 2 ≤ scale) (hell : 1 ≤ ell) (hc : 0 ≤ c) :
    let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
    let upper := 3 * Real.sqrt (r : ℝ) * scale * S
    initializationPostFirstKickRadialAffineHardCutoffInteriorError r target
      lower upper upper upper scale (40 * S * Real.sqrt (c * Real.log ell)) a b ≤
      (1 / 4 : ℝ) *
        (initializationPostFirstKickRadialLocalShellErrorConstant target a b * S ^ 5 / scale +
          2 * (12 * (|a| + |b| * target.coefficientSum) / Real.sqrt (6 * Real.pi)) *
            Real.sqrt (108 * Real.pi) * S ^ 2 * ell ^ (-c)) := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hSpos : 0 < S := by linarith
  have hcoeff := target.coefficientSum_nonneg
  have hq0 : ((r : ℝ) * scale ^ 2 / (9 * S ^ 2)) /
      (6 * (r : ℝ) * scale ^ 2) = 1 / (54 * S ^ 2) := by
    field_simp
    ring
  have hmoment := postKickPopulationGaussianLocalMomentErrorBound_le_normalizedPhysicalShell
    hr target hscale hS hdominance (a := a) (b := b)
  dsimp only at hmoment
  have htail :
      Real.exp (-((((r : ℝ) * scale ^ 2 / (9 * S ^ 2)) /
        (6 * (r : ℝ) * scale ^ 2)) / 2) *
          (40 * S * Real.sqrt (c * Real.log ell)) ^ 2) *
        Real.sqrt (Real.pi / ((((r : ℝ) * scale ^ 2 / (9 * S ^ 2)) /
          (6 * (r : ℝ) * scale ^ 2)) / 2)) ≤
        (Real.sqrt (108 * Real.pi) * S) * ell ^ (-c) := by
    rw [hq0]
    exact postKickPopulationGaussianTail_le_normalizedWindow hell hSpos hc
  dsimp only [initializationPostFirstKickRadialAffineHardCutoffInteriorError]
  calc
    _ ≤ (1 / 4 : ℝ) *
        (initializationPostFirstKickRadialLocalShellErrorConstant target a b * S ^ 5 / scale +
          (4 * (3 * Real.sqrt (r : ℝ) * scale * S) *
            (|a| + |b| * target.coefficientSum) /
              (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) *
                ((Real.sqrt (108 * Real.pi) * S) * ell ^ (-c)) +
          (4 * (3 * Real.sqrt (r : ℝ) * scale * S) *
            (|a| + |b| * target.coefficientSum) /
              (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) *
                ((Real.sqrt (108 * Real.pi) * S) * ell ^ (-c))) := by gcongr
    _ = _ := by
      rw [postKickPopulationAffineProfileCap_normalized hr hscale]
      ring

#print axioms initializationPostFirstKickRadialAffineHardCutoffInteriorError_le_normalizedShell

/-- The target-dependent constant after combining local error and tails. -/
def initializationPostFirstKickRadialInteriorShellErrorConstant
    (target : RealTrigPolynomial) (a b : ℝ) : ℝ :=
  (1 / 4 : ℝ) *
    (initializationPostFirstKickRadialLocalShellErrorConstant target a b +
      2 * (12 * (|a| + |b| * target.coefficientSum) / Real.sqrt (6 * Real.pi)) *
        Real.sqrt (108 * Real.pi))

/-- The literal normalized interior expression has the manuscript's
`10*K-lambda` rate, including both Gaussian tails. -/
theorem initializationPostFirstKickRadialAffineHardCutoffInteriorError_le_logPower
    {r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    {ell K lambda a b : ℝ} (hell : 1 ≤ ell) (hK : 0 ≤ K)
    (hlambda : 10 * K ≤ lambda) :
    let scale := ell ^ lambda
    let S := ell ^ (2 * K)
    let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
    let upper := 3 * Real.sqrt (r : ℝ) * scale * S
    initializationPostFirstKickRadialAffineHardCutoffInteriorError r target
      lower upper upper upper scale
      (40 * S * Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)) a b ≤
      initializationPostFirstKickRadialInteriorShellErrorConstant target a b *
        ell ^ (10 * K - lambda) := by
  have hellpos : 0 < ell := by linarith
  have hscale : 0 < ell ^ lambda := Real.rpow_pos_of_pos hellpos _
  have hS : 1 ≤ ell ^ (2 * K) := Real.one_le_rpow hell (by positivity)
  have hSsq : (ell ^ (2 * K)) ^ 2 = ell ^ (4 * K) := by
    rw [pow_two, ← Real.rpow_add hellpos]
    congr 1
    ring
  have hSfive : (ell ^ (2 * K)) ^ 5 = ell ^ (10 * K) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hellpos.le]
    congr 1
    norm_num
    ring
  have hdominance : (ell ^ (2 * K)) ^ 2 ≤ ell ^ lambda := by
    rw [hSsq]
    exact Real.rpow_le_rpow_of_exponent_le hell (by linarith)
  have hlocalRate : (ell ^ (2 * K)) ^ 5 / ell ^ lambda =
      ell ^ (10 * K - lambda) := by rw [hSfive, Real.rpow_sub hellpos]
  have htailRate : (ell ^ (2 * K)) ^ 2 * ell ^ (-(lambda + 10 * K + 1)) ≤
      ell ^ (10 * K - lambda) := by
    rw [hSsq, ← Real.rpow_add hellpos]
    exact Real.rpow_le_rpow_of_exponent_le hell (by linarith)
  have hcoeff := target.coefficientSum_nonneg
  have hnormalized := initializationPostFirstKickRadialAffineHardCutoffInteriorError_le_normalizedShell
    hr target hscale hS hdominance hell (by linarith : 0 ≤ lambda + 10 * K + 1)
    (a := a) (b := b)
  dsimp only at hnormalized ⊢
  calc
    _ ≤ (1 / 4 : ℝ) *
        (initializationPostFirstKickRadialLocalShellErrorConstant target a b *
          (ell ^ (2 * K)) ^ 5 / ell ^ lambda +
          2 * (12 * (|a| + |b| * target.coefficientSum) / Real.sqrt (6 * Real.pi)) *
            Real.sqrt (108 * Real.pi) * (ell ^ (2 * K)) ^ 2 *
              ell ^ (-(lambda + 10 * K + 1))) := hnormalized
    _ = (1 / 4 : ℝ) *
        (initializationPostFirstKickRadialLocalShellErrorConstant target a b *
          ell ^ (10 * K - lambda) +
          (2 * (12 * (|a| + |b| * target.coefficientSum) / Real.sqrt (6 * Real.pi)) *
            Real.sqrt (108 * Real.pi)) *
              ((ell ^ (2 * K)) ^ 2 * ell ^ (-(lambda + 10 * K + 1)))) := by
      rw [mul_div_assoc, hlocalRate]
      ring
    _ ≤ (1 / 4 : ℝ) *
        (initializationPostFirstKickRadialLocalShellErrorConstant target a b *
          ell ^ (10 * K - lambda) +
          (2 * (12 * (|a| + |b| * target.coefficientSum) / Real.sqrt (6 * Real.pi)) *
            Real.sqrt (108 * Real.pi)) * ell ^ (10 * K - lambda)) := by gcongr
    _ = _ := by
      dsimp only [initializationPostFirstKickRadialInteriorShellErrorConstant]
      ring

#print axioms initializationPostFirstKickRadialAffineHardCutoffInteriorError_le_logPower

/-- At the manuscript's strict exponent gap, the literal interior square
eventually fits its half-budget, uniformly over every nonzero rank. -/
theorem eventually_radialInterior_sq_le_half_budget
    (target : RealTrigPolynomial) {K lambda a b tolerance : ℝ}
    (hK : 0 ≤ K) (hgap : 10 * K < lambda) (htolerance : 0 < tolerance) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, r ≠ 0 →
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      (initializationPostFirstKickRadialAffineHardCutoffInteriorError r target
        lower upper upper upper scale
        (40 * S * Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)) a b) ^ 2 ≤
        tolerance ^ 2 / 2 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrate := ((tendsto_rpow_neg_atTop (sub_pos.mpr hgap)).comp hlog).const_mul
    (initializationPostFirstKickRadialInteriorShellErrorConstant target a b)
  simp only [mul_zero] at hrate
  have hsmall := hrate.eventually (gt_mem_nhds (half_pos htolerance))
  filter_upwards [hsmall, hlog.eventually (Filter.eventually_ge_atTop (1 : ℝ))]
    with n hn hell
  intro r hr
  change 1 ≤ Real.log (n : ℝ) at hell
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hellpos : 0 < Real.log (n : ℝ) := by linarith
  have hbound := initializationPostFirstKickRadialAffineHardCutoffInteriorError_le_logPower
    hr target hell hK hgap.le (a := a) (b := b)
  let upper := 3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
    (Real.log (n : ℝ)) ^ (2 * K)
  have hupper : 0 ≤ upper := by dsimp only [upper]; positivity
  have hnonneg := initializationPostFirstKickRadialAffineHardCutoffInteriorError_nonneg
    hr target (lower := (r : ℝ) * ((Real.log (n : ℝ)) ^ lambda) ^ 2 /
      (9 * ((Real.log (n : ℝ)) ^ (2 * K)) ^ 2))
    (upper := upper) (tangentLipschitz := upper) (remainder := upper)
    (scale := (Real.log (n : ℝ)) ^ lambda)
    (U := 40 * (Real.log (n : ℝ)) ^ (2 * K) *
      Real.sqrt ((lambda + 10 * K + 1) * Real.log (Real.log (n : ℝ)))) (a := a) (b := b)
    (by positivity) hupper hupper hupper (by positivity)
  have hhalf := hbound.trans (show
      initializationPostFirstKickRadialInteriorShellErrorConstant target a b *
        (Real.log (n : ℝ)) ^ (10 * K - lambda) ≤ tolerance / 2 by
    simpa only [Function.comp_apply, show 10 * K - lambda = -(lambda - 10 * K) by ring]
      using hn.le)
  have hsquare := pow_le_pow_left₀ hnonneg hhalf 2
  dsimp only at hsquare ⊢
  nlinarith [sq_nonneg tolerance]

#print axioms initializationPostFirstKickRadialAffineHardCutoffInteriorError_nonneg
#print axioms eventually_radialInterior_sq_le_half_budget

/-- Actual interior defect with the sharp local kernel error and shared tails. -/
theorem abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_radialInterior
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (expansion d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hL : 0 ≤ tangentLipschitz) (hM : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hxInterior : x ∈ Icc (-1 + 2 * d) (1 - 2 * d)) (hwindow : U / scale ≤ d)
    (hcalibration : remainder * (U / scale) ≤ Real.sqrt lower / 2) :
    |postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun y ↦ a + b * target.eval y)
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x| ≤
      initializationPostFirstKickRadialAffineHardCutoffInteriorError r target
        lower upper tangentLipschitz remainder scale U a b := by
  dsimp only [initializationPostFirstKickRadialAffineHardCutoffInteriorError]
  apply abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_of_localBound
    hr target expansion d hlower hupper hscale hU hzShell hxInterior hwindow
  exact abs_integral_postKickPopulation_local_affineHardCutoffProfile_error_le_radialUniformScalar
    hr target expansion d hlower hupper hL hM hscale hU hzShell hxInterior hwindow hcalibration

#print axioms abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_of_localBound
#print axioms abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_of_refinedShell
#print axioms abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_radialInterior

/-- Interior contribution with refined physical tangent and remainder
constants. -/
def initializationPostFirstKickRefinedAffineHardCutoffInteriorError
    (r : ℕ) (target : RealTrigPolynomial)
    (lower upper tangentLipschitz remainder scale U a b : ℝ) : ℝ :=
  let C1 := postKickPopulationAffineProfileVariationCoefficient
    r scale upper tangentLipschitz target a b
  let C2 := postKickPopulationLocalKernelErrorCoefficient
    r scale remainder upper U
  let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
    (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
  let tail := Real.exp (-(a0 / 2) * U ^ 2) * Real.sqrt (Real.pi / (a0 / 2))
  let localError := postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale P a0 a1
  (1 / 4 : ℝ) * (localError + P * tail + P * tail)

/-- Refined scalar defect radius; unlike the legacy radius, it contains no
coordinatewise full-entry quantity. -/
def initializationPostFirstKickRefinedAffineHardCutoffDefectRadius
    (r : ℕ) (target : RealTrigPolynomial)
    (lower upper tangentLipschitz remainder scale U cutoff a b : ℝ) : ℝ :=
  let E := initializationPostFirstKickRefinedAffineHardCutoffInteriorError
    r target lower upper tangentLipschitz remainder scale U a b
  let V := |a| + |b| * target.coefficientSum
  let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
  Real.sqrt (E ^ 2 + (V + C / 2) ^ 2 * (2 * cutoff))

/-- Common L2 assembly for any proved interior bound and endpoint integral. -/
theorem norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_of_interiorBoundaryBudgets
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion cutoff : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale a b boundaryBudget E : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff)
    (hbudget : 0 ≤ boundaryBudget) (hE : 0 ≤ E)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hpoint : ∀ x ∈ Icc (-1 + 2 * cutoff) (1 - 2 * cutoff),
      |postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun y ↦ a + b * target.eval y)
        (postKickPopulationGaussianHardCutoffCandidate cutoff scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x| ≤ E)
    (hboundary : ∫ x, (postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun y ↦ a + b * target.eval y)
        (postKickPopulationGaussianHardCutoffCandidate cutoff scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x) ^ 2
        ∂(normalizedIntervalMeasure.restrict
          (postKickPopulationBoundaryLayer (2 * cutoff))) ≤ boundaryBudget) :
    ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := a) (b := b) hr target expansion hlower hupper hscale hcutoff
        hzShell.1 hzShell.2.1‖ ≤
      Real.sqrt (E ^ 2 + boundaryBudget) := by
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let tangent := initializationPostFirstKickTangentVector target expansion z
  let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
  let h := postKickPopulationGaussianHardCutoffCandidate cutoff scale tangent v
  let f := postKickPopulationParametrixDefect r Theta v h
  let R := E ^ 2 + boundaryBudget
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg (sq_nonneg E) hbudget
  have hf : MeasureTheory.MemLp f 2 normalizedIntervalMeasure :=
    initializationPostFirstKick_affineTargetHardCutoffDefect_memLpTwo
      hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact MeasureTheory.Measure.ae_smul_measure
      (MeasureTheory.ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hoff : ∀ᵐ x ∂(normalizedIntervalMeasure.restrict
      (postKickPopulationBoundaryLayer (2 * cutoff))ᶜ), |f x| ≤ E := by
    have hsource' : ∀ᵐ x ∂(normalizedIntervalMeasure.restrict
        (postKickPopulationBoundaryLayer (2 * cutoff))ᶜ), x ∈ Icc (-1 : ℝ) 1 :=
      MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self hsource
    have hout := MeasureTheory.ae_restrict_mem
      (measurableSet_postKickPopulationBoundaryLayer (2 * cutoff)).compl
      (μ := normalizedIntervalMeasure)
    filter_upwards [hsource', hout] with x hx hout
    have hxInterior : x ∈ Icc (-1 + 2 * cutoff) (1 - 2 * cutoff) :=
      mem_postKickPopulationInterior_of_mem_source_of_not_mem_boundaryLayer
        hx (by simpa only [mem_compl_iff] using hout)
    exact hpoint x hxInterior
  have hsq :
      (∫ x, (postKickPopulationParametrixDefect r Theta v h x) ^ 2
        ∂normalizedIntervalMeasure) ≤ R := by
    exact integral_sq_normalizedIntervalMeasure_le_sq_add_boundaryLayer
      hf hE hoff hboundary
  apply norm_initializationPostFirstKickAffineTargetHardCutoffDefectL2_le_of_integral_sq_le
    hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1
    (ε := Real.sqrt R) (Real.sqrt_nonneg R)
  rw [Real.sq_sqrt hR]
  simpa only [Theta, tangent, v, h, R] using hsq

/-- Shared interior/endpoint assembly, allowing either the coarse endpoint
estimate or the localized Schur estimate without duplicating the local proof. -/
theorem norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_of_boundaryBudget
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion cutoff : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U a b boundaryBudget : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (hbudget : 0 ≤ boundaryBudget)
    (hwindow : U / scale ≤ cutoff)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2)
    (hboundary : ∫ x, (postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun y ↦ a + b * target.eval y)
        (postKickPopulationGaussianHardCutoffCandidate cutoff scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x) ^ 2
        ∂(normalizedIntervalMeasure.restrict
          (postKickPopulationBoundaryLayer (2 * cutoff))) ≤ boundaryBudget) :
    ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := a) (b := b) hr target expansion hlower hupper hscale hcutoff
        hzShell.1 hzShell.2.1‖ ≤
      Real.sqrt ((initializationPostFirstKickRefinedAffineHardCutoffInteriorError r target
        lower upper tangentLipschitz remainder scale U a b) ^ 2 + boundaryBudget) := by
  apply norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_of_interiorBoundaryBudgets
    hr target expansion cutoff hlower hupper hscale hcutoff hbudget _ hzShell _ hboundary
  · have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hC1 := postKickPopulationAffineProfileVariationCoefficient_nonneg
      hr hscale.ne' hupper htangentLipschitz target a b
    have hC2 := postKickPopulationLocalKernelErrorCoefficient_nonneg
      hr hscale hremainder hupper hU
    have hcoeff := target.coefficientSum_nonneg
    dsimp only [initializationPostFirstKickRefinedAffineHardCutoffInteriorError,
      postKickPopulationGaussianLocalMomentErrorBound]
    positivity
  · intro x hx
    exact abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_of_refinedShell
      hr target expansion cutoff hlower hupper htangentLipschitz hremainder hscale hU
      hzShell hx hwindow hcalibration

/-- The refined shell directly bounds the exact normalized `L²` defect by
the refined radius.  This is the discharge theorem for the `hconstant` and
`hcentered` premises of the safe-budget result below. -/
theorem norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_refinedRadius
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion cutoff : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2)
    (hwindow : U / scale ≤ cutoff)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := a) (b := b) hr target expansion hlower hupper hscale hcutoff
        hzShell.1 hzShell.2.1‖ ≤
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
        lower upper tangentLipschitz remainder scale U cutoff a b := by
  apply norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_of_boundaryBudget
    hr target expansion cutoff hlower hupper htangentLipschitz hremainder hscale hU
    hcutoff (by positivity) hwindow hzShell hcalibration
  exact integral_sq_restrict_boundaryLayer_two_mul_d_initializedHardCutoffDefect_le
    hr target expansion hlower hupper hscale hcutoff h2cutoff hzShell.1 hzShell.2.1

/-- Refined defect radius with the Gaussian-localized endpoint contribution. -/
def initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius
    (r : ℕ) (target : RealTrigPolynomial)
    (lower upper tangentLipschitz remainder scale U cutoff a b : ℝ) : ℝ :=
  let E := initializationPostFirstKickRefinedAffineHardCutoffInteriorError
    r target lower upper tangentLipschitz remainder scale U a b
  let V := |a| + |b| * target.coefficientSum
  let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
  Real.sqrt (E ^ 2 +
    (V + C * postKickPopulationGaussianLocalizedSchurBound r lower) ^ 2 * (2 * cutoff))

/-- The candidate's size and localized row mass cancel their Gaussian and
rank factors exactly. The endpoint cost depends only on the chord ratio. -/
theorem localizedHardCutoffBoundaryFactor_eq
    {r : ℕ} (hr : r ≠ 0) {lower : ℝ} (hlower : 0 < lower) (upper V : ℝ) :
    (4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))) *
        postKickPopulationGaussianLocalizedSchurBound r lower =
      upper * V / Real.sqrt lower := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hrad : Real.pi / (lower / (6 * (r : ℝ))) =
      (6 * Real.pi * (r : ℝ)) / lower := by
    field_simp
  unfold postKickPopulationGaussianLocalizedSchurBound
  rw [hrad, Real.sqrt_div (by positivity)]
  have hden : Real.sqrt (6 * Real.pi * (r : ℝ)) ≠ 0 := by positivity
  have hl : Real.sqrt lower ≠ 0 := by positivity
  field_simp

#print axioms localizedHardCutoffBoundaryFactor_eq

/-- Sharp radial interior error plus the rank-free localized endpoint term. -/
def initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius
    (r : ℕ) (target : RealTrigPolynomial)
    (lower upper tangentLipschitz remainder scale U cutoff a b : ℝ) : ℝ :=
  let E := initializationPostFirstKickRadialAffineHardCutoffInteriorError
    r target lower upper tangentLipschitz remainder scale U a b
  let V := |a| + |b| * target.coefficientSum
  Real.sqrt (E ^ 2 + (V + upper * V / Real.sqrt lower) ^ 2 * (2 * cutoff))

/-- The actual L2 defect has both the sharp radial interior estimate and
the localized endpoint gain, through the common L2 assembly. -/
theorem norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_radialLocalizedRadius
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (expansion cutoff : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hL : 0 ≤ tangentLipschitz) (hM : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2) (hwindow : U / scale ≤ cutoff)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder * (U / scale) ≤ Real.sqrt lower / 2) :
    ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := a) (b := b) hr target expansion hlower hupper hscale hcutoff
        hzShell.1 hzShell.2.1‖ ≤
      initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius r target
        lower upper tangentLipschitz remainder scale U cutoff a b := by
  dsimp only [initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius]
  refine norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_of_interiorBoundaryBudgets
    hr target expansion cutoff hlower hupper hscale hcutoff (by positivity) ?_ hzShell ?_ ?_
  · exact initializationPostFirstKickRadialAffineHardCutoffInteriorError_nonneg
      hr target hlower hupper hL hM hscale
  · intro x hx
    exact abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le_radialInterior
      hr target expansion cutoff hlower hupper hL hM hscale hU hzShell hx hwindow hcalibration
  · have h := integral_sq_initializedHardCutoffBoundaryDefect_le_localizedSchur
      (a := a) (b := b) hr target expansion hlower hupper hscale hcutoff h2cutoff
      hzShell.1 hzShell.2.1
    dsimp only at h
    rw [localizedHardCutoffBoundaryFactor_eq hr hlower] at h
    exact h

#print axioms
  norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_of_interiorBoundaryBudgets
#print axioms
  norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_radialLocalizedRadius

/-- Scalar calibration of the localized radius with its rank-free endpoint
factor. Interior and endpoint contributions each spend half the tolerance. -/
theorem initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius_le
    {r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    {lower upper tangentLipschitz remainder scale U cutoff a b tolerance : ℝ}
    (hlower : 0 < lower) (htolerance : 0 ≤ tolerance)
    (hinterior : (initializationPostFirstKickRefinedAffineHardCutoffInteriorError
      r target lower upper tangentLipschitz remainder scale U a b) ^ 2 ≤ tolerance ^ 2 / 2)
    (hboundary :
      ((|a| + |b| * target.coefficientSum) +
        upper * (|a| + |b| * target.coefficientSum) / Real.sqrt lower) ^ 2 *
          (2 * cutoff) ≤ tolerance ^ 2 / 2) :
    initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius r target
      lower upper tangentLipschitz remainder scale U cutoff a b ≤ tolerance := by
  dsimp only [initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius]
  rw [localizedHardCutoffBoundaryFactor_eq hr hlower]
  calc
    _ ≤ Real.sqrt (tolerance ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = tolerance := Real.sqrt_sq htolerance

#print axioms initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius_le

/-- The sharp radial radius spends half the tolerance on each of the
interior and localized endpoint contributions. -/
theorem initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius_le
    (r : ℕ) (target : RealTrigPolynomial)
    {lower upper tangentLipschitz remainder scale U cutoff a b tolerance : ℝ}
    (htolerance : 0 ≤ tolerance)
    (hinterior : (initializationPostFirstKickRadialAffineHardCutoffInteriorError
      r target lower upper tangentLipschitz remainder scale U a b) ^ 2 ≤ tolerance ^ 2 / 2)
    (hboundary :
      ((|a| + |b| * target.coefficientSum) +
        upper * (|a| + |b| * target.coefficientSum) / Real.sqrt lower) ^ 2 *
          (2 * cutoff) ≤ tolerance ^ 2 / 2) :
    initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius r target
      lower upper tangentLipschitz remainder scale U cutoff a b ≤ tolerance := by
  dsimp only [initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius]
  calc
    _ ≤ Real.sqrt (tolerance ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = tolerance := Real.sqrt_sq htolerance

#print axioms initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius_le

/-- Both scalar L2 shares are eventually calibrated at the manuscript's
strict exponent gap, uniformly over nonzero rank. No radius bound remains
as a hypothesis. Actual shell membership is a separate probabilistic input. -/
theorem eventually_radialLocalizedRadius_le_tolerance
    (target : RealTrigPolynomial) {K lambda a b tolerance : ℝ}
    (hK : 0 ≤ K) (hgap : 10 * K < lambda) (htolerance : 0 < tolerance) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, r ≠ 0 →
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let U := 40 * S * Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      let cutoff := 160 * ell ^ (2 * K - lambda) *
        Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius r target
        lower upper upper upper scale U cutoff a b ≤ tolerance := by
  have hcoeff := target.coefficientSum_nonneg
  have hinterior := eventually_radialInterior_sq_le_half_budget
    target hK hgap htolerance (a := a) (b := b)
  have hendpoint := eventually_localizedBoundaryContribution_le_half_budget
    hK hgap (by linarith : 0 ≤ lambda + 10 * K + 1)
    (by positivity : 0 ≤ |a| + |b| * target.coefficientSum) htolerance
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hinterior, hendpoint, hlog] with n hi he hell
  intro r hr
  change 1 ≤ Real.log (n : ℝ) at hell
  have hellpos : 0 < Real.log (n : ℝ) := by linarith
  have hscale : 0 < (Real.log (n : ℝ)) ^ lambda := by positivity
  have hSpos : 0 < (Real.log (n : ℝ)) ^ (2 * K) := by positivity
  have hratio := normalizedPhysicalShell_upper_div_sqrt_lower hr hscale hSpos
  have hSsq : ((Real.log (n : ℝ)) ^ (2 * K)) ^ 2 =
      (Real.log (n : ℝ)) ^ (4 * K) := by
    rw [pow_two, ← Real.rpow_add hellpos]
    congr 1
    ring
  rw [hSsq] at hratio
  have hboundary := he (9 * (Real.log (n : ℝ)) ^ (4 * K)) (by positivity) le_rfl
  dsimp only at hi hboundary ⊢
  apply initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius_le
    r target htolerance.le (hi r hr)
  rw [show
    (3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
        (Real.log (n : ℝ)) ^ (2 * K)) * (|a| + |b| * target.coefficientSum) /
      Real.sqrt ((r : ℝ) * ((Real.log (n : ℝ)) ^ lambda) ^ 2 /
        (9 * ((Real.log (n : ℝ)) ^ (2 * K)) ^ 2)) =
      (9 * (Real.log (n : ℝ)) ^ (4 * K)) *
        (|a| + |b| * target.coefficientSum) by
      rw [mul_div_right_comm, hSsq, hratio]]
  convert hboundary using 1
  first | rfl | ring

#print axioms eventually_radialLocalizedRadius_le_tolerance

/-- The literal radial L2 radius decays at a prescribed inverse-log rate,
uniformly over nonzero ranks. This supplies a shrinking, not merely fixed,
parametrix defect budget for the manuscript's low-filter estimate. -/
theorem eventually_radialLocalizedRadius_le_logRate
    (target : RealTrigPolynomial) {K lambda a b rate tolerance : ℝ}
    (hK : 0 ≤ K) (hrate : 0 ≤ rate) (hgap : 10 * K + 2 * rate < lambda)
    (htolerance : 0 < tolerance) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, r ≠ 0 →
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let U := 40 * S * Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      let cutoff := 160 * ell ^ (2 * K - lambda) *
        Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius r target
        lower upper upper upper scale U cutoff a b ≤ tolerance * ell ^ (-rate) := by
  have hcoeff := target.coefficientSum_nonneg
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi := ((tendsto_rpow_neg_atTop
    (by linarith : 0 < lambda - 10 * K - rate)).comp hlog).const_mul
      (initializationPostFirstKickRadialInteriorShellErrorConstant target a b)
  simp only [mul_zero] at hi
  have hismall := hi.eventually (gt_mem_nhds (half_pos htolerance))
  have he := eventually_localizedBoundaryContribution_le_logRate
    hK hgap (by linarith : 0 ≤ lambda + 10 * K + 1)
    (by positivity : 0 ≤ |a| + |b| * target.coefficientSum) htolerance
  filter_upwards [hismall, he, hlog.eventually (Filter.eventually_ge_atTop (1 : ℝ))]
    with n hn he hell
  change 1 ≤ Real.log (n : ℝ) at hell
  have hellpos : 0 < Real.log (n : ℝ) := by linarith
  have hscale : 0 < (Real.log (n : ℝ)) ^ lambda := by positivity
  have hSpos : 0 < (Real.log (n : ℝ)) ^ (2 * K) := by positivity
  have htol : 0 < tolerance * (Real.log (n : ℝ)) ^ (-rate) := by positivity
  intro r hr
  have hbound := initializationPostFirstKickRadialAffineHardCutoffInteriorError_le_logPower
    hr target hell hK (by linarith : 10 * K ≤ lambda) (a := a) (b := b)
  have hscaled := mul_le_mul_of_nonneg_right hn.le
    (Real.rpow_nonneg hellpos.le (-rate))
  simp only [Function.comp_apply] at hscaled
  have hiRate : -(lambda - 10 * K - rate) + -rate = 10 * K - lambda := by ring
  rw [mul_assoc, ← Real.rpow_add hellpos, hiRate] at hscaled
  have hhalf := hbound.trans hscaled
  have hupper : 0 ≤ 3 * Real.sqrt (r : ℝ) *
      (Real.log (n : ℝ)) ^ lambda * (Real.log (n : ℝ)) ^ (2 * K) := by positivity
  have hnonneg := initializationPostFirstKickRadialAffineHardCutoffInteriorError_nonneg
    hr target (lower := (r : ℝ) * ((Real.log (n : ℝ)) ^ lambda) ^ 2 /
      (9 * ((Real.log (n : ℝ)) ^ (2 * K)) ^ 2))
    (upper := 3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
      (Real.log (n : ℝ)) ^ (2 * K))
    (tangentLipschitz := 3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
      (Real.log (n : ℝ)) ^ (2 * K))
    (remainder := 3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
      (Real.log (n : ℝ)) ^ (2 * K))
    (scale := (Real.log (n : ℝ)) ^ lambda)
    (U := 40 * (Real.log (n : ℝ)) ^ (2 * K) *
      Real.sqrt ((lambda + 10 * K + 1) * Real.log (Real.log (n : ℝ)))) (a := a) (b := b)
    (by positivity) hupper hupper hupper (by positivity)
  have hsquare := pow_le_pow_left₀ hnonneg hhalf 2
  have hratio := normalizedPhysicalShell_upper_div_sqrt_lower hr hscale hSpos
  have hSsq : ((Real.log (n : ℝ)) ^ (2 * K)) ^ 2 =
      (Real.log (n : ℝ)) ^ (4 * K) := by
    rw [pow_two, ← Real.rpow_add hellpos]
    congr 1
    ring
  rw [hSsq] at hratio
  have hboundary := he (9 * (Real.log (n : ℝ)) ^ (4 * K)) (by positivity) le_rfl
  dsimp only at hbound hsquare hboundary ⊢
  apply initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius_le
    r target htol.le (by nlinarith [sq_nonneg (tolerance * (Real.log (n : ℝ)) ^ (-rate))])
  rw [show
    (3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
        (Real.log (n : ℝ)) ^ (2 * K)) * (|a| + |b| * target.coefficientSum) /
      Real.sqrt ((r : ℝ) * ((Real.log (n : ℝ)) ^ lambda) ^ 2 /
        (9 * ((Real.log (n : ℝ)) ^ (2 * K)) ^ 2)) =
      (9 * (Real.log (n : ℝ)) ^ (4 * K)) *
        (|a| + |b| * target.coefficientSum) by
      rw [mul_div_right_comm, hSsq, hratio]]
  convert hboundary using 1
  first | rfl | ring

#print axioms eventually_radialLocalizedRadius_le_logRate

/-- The manuscript window eventually satisfies every scalar geometric
condition in the radial L2 theorem at the same strict exponent gap. -/
theorem eventually_normalizedRadialShell_window_calibration
    {K lambda : ℝ} (hK : 0 ≤ K) (hgap : 10 * K < lambda) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) ∧
      ∀ r : ℕ, r ≠ 0 →
        let ell := Real.log (n : ℝ)
        let scale := ell ^ lambda
        let S := ell ^ (2 * K)
        let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
        let upper := 3 * Real.sqrt (r : ℝ) * scale * S
        let U := 40 * S * Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
        let cutoff := 160 * ell ^ (2 * K - lambda) *
          Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
        0 ≤ cutoff ∧ 2 * cutoff ≤ 2 ∧ U / scale ≤ cutoff ∧
          upper * (U / scale) ≤ Real.sqrt lower / 2 := by
  have hc : 0 ≤ lambda + 10 * K + 1 := by linarith
  have hcutRate := (tendsto_logPower_mul_sqrt_logLog
    (by linarith : 2 * K < lambda) hc).const_mul 160
  have hcalRate := (tendsto_logPower_mul_sqrt_logLog
    (by linarith : 6 * K < lambda) hc).const_mul 720
  simp only [mul_zero] at hcutRate hcalRate
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hcutRate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hcalRate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hlog]
    with n hcutSmall hcalSmall hell
  change 1 ≤ Real.log (n : ℝ) at hell
  refine ⟨hell, ?_⟩
  intro r hr
  let ell := Real.log (n : ℝ)
  let scale := ell ^ lambda
  let S := ell ^ (2 * K)
  let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
  let upper := 3 * Real.sqrt (r : ℝ) * scale * S
  let U := 40 * S * Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
  let cutoff := 160 * ell ^ (2 * K - lambda) *
    Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
  have hellpos : 0 < ell := by dsimp only [ell]; linarith
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hscale : 0 < scale := Real.rpow_pos_of_pos hellpos _
  have hSpos : 0 < S := Real.rpow_pos_of_pos hellpos _
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hcut : cutoff < 1 := by
    simpa only [Function.comp_apply, cutoff, ell, mul_assoc] using hcutSmall
  have hcutEq : cutoff = 4 * (U / scale) := by
    dsimp only [cutoff, U, scale, S]
    rw [Real.rpow_sub hellpos]
    ring
  have hpowers : S ^ 3 / scale = ell ^ (6 * K - lambda) := by
    dsimp only [S, scale]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hellpos.le, ← Real.rpow_sub hellpos]
    congr 1
    ring
  have hnormalized : 9 * S ^ 2 * (U / scale) ≤ 1 / 2 := by
    calc
      _ = (720 * ell ^ (6 * K - lambda) *
          Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)) / 2 := by
        rw [← hpowers]
        dsimp only [U]
        ring
      _ ≤ 1 / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
        simpa only [Function.comp_apply, ell, mul_assoc] using hcalSmall.le
  change 0 ≤ cutoff ∧ 2 * cutoff ≤ 2 ∧ U / scale ≤ cutoff ∧
    upper * (U / scale) ≤ Real.sqrt lower / 2
  refine ⟨?_, by linarith, ?_, ?_⟩
  · dsimp only [cutoff]
    positivity
  · rw [hcutEq]
    nlinarith [div_nonneg hU hscale.le]
  · have hsqrt : 0 < Real.sqrt lower := by dsimp only [lower]; positivity
    have hratio := normalizedPhysicalShell_upper_div_sqrt_lower hr hscale hSpos
    change upper / Real.sqrt lower = 9 * S ^ 2 at hratio
    have hdiv : (upper * (U / scale)) / Real.sqrt lower ≤ 1 / 2 := by
      calc
        _ = (upper / Real.sqrt lower) * (U / scale) := by ring
        _ = 9 * S ^ 2 * (U / scale) := by rw [hratio]
        _ ≤ _ := hnormalized
    calc
      _ ≤ (1 / 2) * Real.sqrt lower := (div_le_iff₀ hsqrt).mp hdiv
      _ = _ := by ring

#print axioms eventually_normalizedRadialShell_window_calibration

/-- The sharp radius reuses the same interior calculation and the localized
endpoint estimate, preserving the inverse chord-scale gain in the L2 bound. -/
theorem norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_localizedRadius
    {n r : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion cutoff : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2)
    (hwindow : U / scale ≤ cutoff)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := a) (b := b) hr target expansion hlower hupper hscale hcutoff
        hzShell.1 hzShell.2.1‖ ≤
      initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius r target
        lower upper tangentLipschitz remainder scale U cutoff a b := by
  apply norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_of_boundaryBudget
    hr target expansion cutoff hlower hupper htangentLipschitz hremainder hscale hU
    hcutoff (by positivity) hwindow hzShell hcalibration
  exact integral_sq_initializedHardCutoffBoundaryDefect_le_localizedSchur
    hr target expansion hlower hupper hscale hcutoff h2cutoff hzShell.1 hzShell.2.1

#print axioms
  norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_of_boundaryBudget
#print axioms norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_refinedRadius
#print axioms norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_localizedRadius

/-- The legacy radius is exactly the coarse specialization of the refined
one. -/
theorem initializationPostFirstKickRefinedAffineHardCutoffDefectRadius_coarse
    (n r : ℕ) (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion lower upper scale U cutoff a b : ℝ) :
    initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
        lower upper
        (Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion))
        (2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion))
        scale U cutoff a b =
      initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
        expansion lower upper scale U cutoff a b := by
  rfl

/-- Exact square splitting for the refined defect radius. -/
theorem initializationPostFirstKickRefinedAffineHardCutoffDefectRadius_le
    (r : ℕ) (target : RealTrigPolynomial)
    (lower upper tangentLipschitz remainder scale U cutoff a b tolerance : ℝ)
    (htolerance : 0 ≤ tolerance)
    (hinterior :
      (initializationPostFirstKickRefinedAffineHardCutoffInteriorError r target
        lower upper tangentLipschitz remainder scale U a b) ^ 2 ≤ tolerance ^ 2 / 2)
    (hboundary :
      let V := |a| + |b| * target.coefficientSum
      let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
      (V + C / 2) ^ 2 * (2 * cutoff) ≤ tolerance ^ 2 / 2) :
    initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
        lower upper tangentLipschitz remainder scale U cutoff a b ≤ tolerance := by
  unfold initializationPostFirstKickRefinedAffineHardCutoffDefectRadius
  rw [Real.sqrt_le_left htolerance]
  linarith

/-- Refined local calibration has the same economical normalized-window
constraint, now with the shell remainder constant supplied explicitly. -/
theorem initializationPostFirstKick_refinedNormalizedWindow_le
    {remainder upper q lower : ℝ}
    (hremainder : 0 ≤ remainder) (hupper : 0 ≤ upper) (hq : 0 ≤ q)
    (hcalibration :
      remainder * (2 * q * upper + remainder * q ^ 2) ≤ lower / 2) :
    4 * remainder * upper * q ≤ lower :=
  four_mul_normalizedWindow_le_of_localCalibration
    hremainder hupper hq hcalibration

/-- The scheduled basis tolerances and operator share leave a fixed half
margin in the literal safe budget, independent of the choice of radii. -/
theorem initializationPostFirstKick_safeParametrixBudget_le_half_of_basisRadii
    {n r d L N : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion B A W H : ℝ)
    {lower upper tangentLipschitz remainder scale cutoff step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) {z : InitializationCoordinate n r → ℝ}
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (basisRadius : ℝ → ℝ → ℝ)
    (hconstant :
      ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := 1) (b := 0) hr target expansion hlower hupper hscale hcutoff
            hzShell.1 hzShell.2.1‖ ≤
        basisRadius 1 0)
    (hcentered :
      ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1‖ ≤
        basisRadius (-target.cosine 0) 1)
    (hconstantRadius :
      basisRadius 1 0 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius :
      basisRadius (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hoperator :
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper) :
    initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 ≤ 1 / 2 := by
  have hdefect : initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 ≤ 1 / 4 := by
    unfold initializationPostFirstKickTargetHardCutoffDefectConstant
    have h0 := hconstant.trans hconstantRadius
    have h1 := hcentered.trans hcenteredRadius
    let s := Real.sqrt target.centeredTargetL2Energy⁻¹
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have ht : target.initializationPostFirstKickSafeDefectBasisTolerance * (1 + s) =
        1 / 4 := by
      dsimp only [initializationPostFirstKickSafeDefectBasisTolerance, s]
      field_simp
    have hweighted := mul_le_mul_of_nonneg_left h1 hs
    calc
      _ ≤ target.initializationPostFirstKickSafeDefectBasisTolerance +
          s * target.initializationPostFirstKickSafeDefectBasisTolerance :=
        add_le_add h0 hweighted
      _ = target.initializationPostFirstKickSafeDefectBasisTolerance * (1 + s) := by ring
      _ = 1 / 4 := ht
  have hop := target.initializationPostKick_operator_quarter_budget_of_tolerance
    r hupper hoperator
  unfold initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
  have hnorm := target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant_le_radius
    hr expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1
  have herr : 0 ≤ initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B A W H step epsilon target expansion := by
    exact initializationPostKickAnalyticCurveNetOperatorError_nonneg
      hB hA hW hH hstep hepsilon target expansion
  have hop' : initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B A W H step epsilon target expansion *
      initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
        hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 ≤ 1 / 4 := by
    change initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B A W H step epsilon target expansion *
      (1 + initializationPostFirstKickTargetHardCutoffParametrixNormConstant
        hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1) ≤ 1 / 4
    apply le_trans (mul_le_mul_of_nonneg_left ?_ herr) hop
    simpa only [add_comm] using add_le_add_left hnorm 1
  change initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B A W H step epsilon target expansion *
    (1 + initializationPostFirstKickTargetHardCutoffParametrixNormConstant
      hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1) ≤ 1 / 4
    at hop'
  linarith

/-- Radius-independent assembly of the two basis defects and empirical
operator share. Both coarse and localized radii use this same argument. -/
theorem initializationPostFirstKick_safeParametrixBudget_of_basisRadii
    {n r d L N : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion B A W H : ℝ)
    {lower upper tangentLipschitz remainder scale cutoff step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) {z : InitializationCoordinate n r → ℝ}
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (basisRadius : ℝ → ℝ → ℝ)
    (hconstant :
      ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := 1) (b := 0) hr target expansion hlower hupper hscale hcutoff
            hzShell.1 hzShell.2.1‖ ≤ basisRadius 1 0)
    (hcentered :
      ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1‖ ≤
        basisRadius (-target.cosine 0) 1)
    (hconstantRadius : basisRadius 1 0 ≤ target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius : basisRadius (-target.cosine 0) 1 ≤
      target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hoperator : initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B A W H step epsilon target expansion ≤
      target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper) :
    initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 < 1 := by
  exact lt_of_le_of_lt
    (target.initializationPostFirstKick_safeParametrixBudget_le_half_of_basisRadii
      hr expansion B A W H hB hA hW hH hstep hepsilon hlower hupper hscale hcutoff
      hzShell basisRadius hconstant hcentered hconstantRadius hcenteredRadius hoperator)
    (by norm_num)

#print axioms initializationPostFirstKick_safeParametrixBudget_le_half_of_basisRadii

/-- Once a refined-shell analytic estimate bounds the two exact basis
defects by the refined radii, the scheduled scalar shares close the literal
safe-parametrix budget. -/
theorem initializationPostFirstKick_safeParametrixBudget_of_refinedShellRadii
    {n r d L N : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion B A W H : ℝ)
    {lower upper tangentLipschitz remainder scale U cutoff step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) {z : InitializationCoordinate n r → ℝ}
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hconstant :
      ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := 1) (b := 0) hr target expansion hlower hupper hscale hcutoff
            hzShell.1 hzShell.2.1‖ ≤
        initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff 1 0)
    (hcentered :
      ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1‖ ≤
        initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff (-target.cosine 0) 1)
    (hconstantRadius :
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff 1 0 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius :
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hoperator :
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper) :
    initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 < 1 := by
  exact initializationPostFirstKick_safeParametrixBudget_of_basisRadii
    hr target expansion B A W H hB hA hW hH hstep hepsilon hlower hupper hscale hcutoff
    hzShell _ hconstant hcentered hconstantRadius hcenteredRadius hoperator

/-- End-to-end refined-shell safe budget: the exact constant and centered
basis-defect premises are discharged by the refined `L²` theorem. -/
theorem initializationPostFirstKick_safeParametrixBudget_of_refinedShell
    {n r d L N : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion B A W H : ℝ)
    {lower upper tangentLipschitz remainder scale U cutoff step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2)
    (hwindow : U / scale ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ}
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2)
    (hconstantRadius :
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff 1 0 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius :
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hoperator :
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper) :
    initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 < 1 := by
  have hconstant :=
    norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_refinedRadius
      (a := 1) (b := 0) hr target expansion cutoff hlower hupper
      htangentLipschitz hremainder hscale hU hcutoff h2cutoff hwindow
      hzShell hcalibration (U := U)
  have hcentered :=
    norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_refinedRadius
      (a := -target.cosine 0) (b := 1) hr target expansion cutoff hlower hupper
      htangentLipschitz hremainder hscale hU hcutoff h2cutoff hwindow
      hzShell hcalibration (U := U)
  exact initializationPostFirstKick_safeParametrixBudget_of_refinedShellRadii
    hr target expansion B A W H hB hA hW hH hstep hepsilon hlower hupper
    hscale hcutoff hzShell hconstant hcentered hconstantRadius hcenteredRadius hoperator

/-- The Gaussian-localized radii close the literal safe budget using the
shared basis assembly, without reverting to the coarse endpoint estimate. -/
theorem initializationPostFirstKick_safeParametrixBudget_of_localizedShell
    {n r d L N : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion B A W H : ℝ)
    {lower upper tangentLipschitz remainder scale U cutoff step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2)
    (hwindow : U / scale ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ}
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder *
      (2 * (U / scale) * upper + remainder * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2)
    (hconstantRadius :
      initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff 1 0 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius :
      initializationPostFirstKickLocalizedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hoperator :
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper) :
    initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 < 1 := by
  have hconstant :=
    norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_localizedRadius
      (a := 1) (b := 0) hr target expansion cutoff hlower hupper
      htangentLipschitz hremainder hscale hU hcutoff h2cutoff hwindow hzShell hcalibration
  have hcentered :=
    norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_localizedRadius
      (a := -target.cosine 0) (b := 1) hr target expansion cutoff hlower hupper
      htangentLipschitz hremainder hscale hU hcutoff h2cutoff hwindow hzShell hcalibration
  exact initializationPostFirstKick_safeParametrixBudget_of_basisRadii
    hr target expansion B A W H hB hA hW hH hstep hepsilon hlower hupper hscale hcutoff
    hzShell _ hconstant hcentered hconstantRadius hcenteredRadius hoperator

#print axioms initializationPostFirstKick_safeParametrixBudget_of_basisRadii
#print axioms initializationPostFirstKick_safeParametrixBudget_of_refinedShellRadii
#print axioms initializationPostFirstKick_safeParametrixBudget_of_localizedShell

/-- The sharp radial L2 bounds close the actual safe-parametrix budget
through the existing basis assembly, once scalar and operator shares hold. -/
theorem initializationPostFirstKick_safeParametrixBudget_of_radialLocalizedShell
    {n r d L N : ℕ} (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion B A W H : ℝ)
    {lower upper tangentLipschitz remainder scale U cutoff step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (htangentLipschitz : 0 ≤ tangentLipschitz) (hremainder : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2)
    (hwindow : U / scale ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ}
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder * (U / scale) ≤ Real.sqrt lower / 2)
    (hconstantRadius :
      initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff 1 0 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius :
      initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius r target
          lower upper tangentLipschitz remainder scale U cutoff (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hoperator :
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper) :
    initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L N B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzShell.1 hzShell.2.1 < 1 := by
  apply initializationPostFirstKick_safeParametrixBudget_of_basisRadii
    hr target expansion B A W H hB hA hW hH hstep hepsilon hlower hupper hscale hcutoff
    hzShell
    (fun a b ↦ initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius
      r target lower upper tangentLipschitz remainder scale U cutoff a b)
    ?_ ?_ hconstantRadius hcenteredRadius hoperator
  all_goals
    exact norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_radialLocalizedRadius
      hr target expansion cutoff hlower hupper htangentLipschitz hremainder
      hscale hU hcutoff h2cutoff hwindow hzShell hcalibration

#print axioms initializationPostFirstKick_safeParametrixBudget_of_radialLocalizedShell

/-- The normalized shell's parametrix norm radius is rank independent after
cancelling its common square-root factor. -/
theorem initializationPostFirstKickTargetHardCutoffParametrixNormRadius_normalizedShell
    {r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (scale S : ℝ) :
    initializationPostFirstKickTargetHardCutoffParametrixNormRadius r target
      (3 * Real.sqrt (r : ℝ) * scale * S) =
      (12 / Real.sqrt (6 * Real.pi) *
        (1 + Real.sqrt target.centeredTargetL2Energy⁻¹ *
          (|target.cosine 0| + target.coefficientSum))) * scale * S := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr)
  have hsqrt : Real.sqrt (r : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrpos)
  unfold initializationPostFirstKickTargetHardCutoffParametrixNormRadius
  rw [Real.sqrt_mul (by positivity : 0 ≤ 6 * Real.pi)]
  field_simp
  ring

/-- Any inverse-width accuracy, weighted by the normalized shell's safe
parametrix radius, beats every fixed inverse-log rate. -/
theorem eventually_normalizedShell_weightedWidthAccuracy_le_logRate
    (target : RealTrigPolynomial) {K lambda a rate tolerance : ℝ}
    (hK : 0 ≤ K) (hlambda : 0 ≤ lambda) (ha : 0 < a)
    (hrate : 0 ≤ rate) (htolerance : 0 < tolerance) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, r ≠ 0 →
      2 * (n : ℝ) ^ (-a) *
        (1 + target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius r
          (3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
            (Real.log (n : ℝ)) ^ (2 * K))) ≤
        tolerance * (Real.log (n : ℝ)) ^ (-rate) := by
  let C : ℝ := 12 / Real.sqrt (6 * Real.pi) *
    (1 + Real.sqrt target.centeredTargetL2Energy⁻¹ *
      (|target.cosine 0| + target.coefficientSum))
  have hC : 0 ≤ C := by
    have hcoeff := target.coefficientSum_nonneg
    dsimp only [C]
    positivity
  have hsmall : (fun n : ℕ ↦ 2 * (1 + C) *
      (Real.log (n : ℝ)) ^ (lambda + 2 * K + rate)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ a) := by
    simpa only [Function.comp_def] using
      ((isLittleO_log_rpow_rpow_atTop (lambda + 2 * K + rate) ha).comp_tendsto
        tendsto_natCast_atTop_atTop).const_mul_left (2 * (1 + C))
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hsmall.def htolerance, hlog, Filter.eventually_ge_atTop 1]
    with n hs hell hn
  change 1 ≤ Real.log (n : ℝ) at hell
  have hellpos : 0 < Real.log (n : ℝ) := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbound : 2 * (1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K + rate) ≤
      tolerance * (n : ℝ) ^ a := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 2 * (1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K + rate)),
      abs_of_nonneg (Real.rpow_nonneg hnpos.le a)] using hs
  have hpower : 1 ≤ (Real.log (n : ℝ)) ^ (lambda + 2 * K) :=
    Real.one_le_rpow hell (by linarith)
  have hnorm : 1 + C * (Real.log (n : ℝ)) ^ (lambda + 2 * K) ≤
      (1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K) := by nlinarith
  intro r hr
  rw [initializationPostFirstKickTargetHardCutoffParametrixNormRadius_normalizedShell hr,
    mul_assoc C, ← Real.rpow_add hellpos, Real.rpow_neg hellpos.le,
    ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hellpos rate)).mpr
  calc
    _ ≤ 2 * (n : ℝ) ^ (-a) *
        ((1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K)) *
        (Real.log (n : ℝ)) ^ rate := by gcongr
    _ = (2 * (1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K + rate)) /
        (n : ℝ) ^ a := by
      simp only [Real.rpow_add hellpos, Real.rpow_neg hnpos.le]
      ring
    _ ≤ tolerance := (div_le_iff₀ (Real.rpow_pos_of_pos hnpos a)).mpr hbound

#print axioms eventually_normalizedShell_weightedWidthAccuracy_le_logRate

/-- Any inverse-width accuracy eventually fits the literal safe operator
tolerance on a normalized shell, uniformly over every nonzero hidden rank.
The norm-radius factor is only a fixed target constant times a log power. -/
theorem eventually_normalizedShell_operatorTolerance_dominates_widthAccuracy
    (target : RealTrigPolynomial) {K lambda a : ℝ}
    (hK : 0 ≤ K) (hlambda : 0 ≤ lambda) (ha : 0 < a) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, r ≠ 0 →
      2 * (n : ℝ) ^ (-a) ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r
          (3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
            (Real.log (n : ℝ)) ^ (2 * K)) := by
  let C : ℝ := 12 / Real.sqrt (6 * Real.pi) *
    (1 + Real.sqrt target.centeredTargetL2Energy⁻¹ *
      (|target.cosine 0| + target.coefficientSum))
  have hC : 0 ≤ C := by
    have hcoeff := target.coefficientSum_nonneg
    dsimp only [C]
    positivity
  have hsmall : (fun n : ℕ ↦ 8 * (1 + C) *
      (Real.log (n : ℝ)) ^ (lambda + 2 * K)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ a) := by
    simpa only [Function.comp_def] using
      ((isLittleO_log_rpow_rpow_atTop (lambda + 2 * K) ha).comp_tendsto
        tendsto_natCast_atTop_atTop).const_mul_left (8 * (1 + C))
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hsmall.eventuallyLE, hlog, Filter.eventually_ge_atTop 1]
    with n hsmall hell hn
  change 1 ≤ Real.log (n : ℝ) at hell
  have hellpos : 0 < Real.log (n : ℝ) := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpower : 1 ≤ (Real.log (n : ℝ)) ^ (lambda + 2 * K) :=
    Real.one_le_rpow hell (by linarith)
  have hbound : 8 * (1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K) ≤
      (n : ℝ) ^ a := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 8 * (1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K)),
      abs_of_nonneg (Real.rpow_nonneg hnpos.le a)] using hsmall
  intro r hr
  unfold initializationPostKickSafeAnalyticNetOperatorTolerance
  rw [initializationPostFirstKickTargetHardCutoffParametrixNormRadius_normalizedShell hr,
    mul_assoc C, ← Real.rpow_add hellpos, Real.rpow_neg hnpos.le]
  change 2 * ((n : ℝ) ^ a)⁻¹ ≤
    1 / (4 * (1 + C * (Real.log (n : ℝ)) ^ (lambda + 2 * K)))
  have hden : 0 < 4 * (1 + C * (Real.log (n : ℝ)) ^ (lambda + 2 * K)) := by
    positivity
  apply (le_div_iff₀ hden).mpr
  calc
    _ = (2 * (4 * (1 + C * (Real.log (n : ℝ)) ^ (lambda + 2 * K)))) /
        (n : ℝ) ^ a := by ring
    _ ≤ 1 := (div_le_iff₀ (Real.rpow_pos_of_pos hnpos a)).mpr (by nlinarith)

#print axioms initializationPostFirstKickTargetHardCutoffParametrixNormRadius_normalizedShell
#print axioms eventually_normalizedShell_operatorTolerance_dominates_widthAccuracy

end RealTrigPolynomial

end

end MMNNTrain
