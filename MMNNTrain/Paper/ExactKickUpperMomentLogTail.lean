import MMNNTrain.Paper.ExactKickUpperMomentSchedule
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: The ceiling of log log n chooses a moment order; factorial and Markov bounds
give an inverse-log coordinate tail.
Lean entry: `measure_exactKickCoordinate_abs_gt_scaled_logpow_le_of_moment`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Inverse-log calibration of exact-kick coordinate moments

The moment order is the ceiling of `log log n`, plus one.  The scalar
calibration below uses only `Gamma (m + 1) = m!` and `m! ≤ m^m`; no Stirling
asymptotic is needed.  The Markov adapter keeps the moment estimate as an
explicit input, so the row-covariance and residual event calibration remains
separate.
-/

namespace MMNNTrain

open MeasureTheory Set
open Filter Topology
open scoped ENNReal

noncomputable section

/-- The integer moment order used for the inverse-log tail schedule. -/
noncomputable def exactKickUpperMomentLogOrder (n : ℕ) : ℕ :=
  Nat.ceil (Real.log (Real.log (n : ℝ))) + 1

/-- Eventually, the factorial prefactor at logarithmic moment order is
absorbed by half of the threshold power, leaving any prescribed inverse-log
charge.  This is the scalar part of the high-moment Markov schedule. -/
theorem eventually_exactKickUpperMoment_factorial_le_log_power
    {D K R : ℝ} (hD : 0 < D) (hK : 0 < K) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop,
      6 * (6 * R) ^ exactKickUpperMomentLogOrder n *
          (exactKickUpperMomentLogOrder n).factorial ≤
        (Real.log (n : ℝ)) ^
          (K * (exactKickUpperMomentLogOrder n : ℝ) - D) := by
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  let x : ℕ → ℝ := fun n ↦ Real.log (L n)
  let p : ℕ → ℕ := fun n ↦ Nat.ceil (x n) + 1
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx : Tendsto x atTop atTop := Real.tendsto_log_atTop.comp hL
  have hlogLittleO :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < K / 8 by positivity)).comp_tendsto hL
  have hlogBound := hlogLittleO.eventuallyLE
  have hpow8 : Tendsto (fun n ↦ L n ^ (K / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp hL
  have hpow4 : Tendsto (fun n ↦ L n ^ (K / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp hL
  let C : ℝ := 6 * R
  filter_upwards [hL.eventually_ge_atTop 6,
    hx.eventually_ge_atTop (2 * (D + 1) / K),
    hpow8.eventually_ge_atTop 3,
    hpow4.eventually_ge_atTop (max 3 C), hlogBound]
      with n hLlarge hxlarge hpow8large hpow4large hlogBound
  have hLpos : 0 < L n := by dsimp [L]; linarith
  have hLone : 1 ≤ L n := by dsimp [L]; linarith
  have hxnonneg : 0 ≤ x n := by
    dsimp [x]
    apply Real.log_nonneg
    dsimp [L]
    linarith
  have hpLower : x n ≤ (p n : ℝ) := by
    dsimp [p]
    have hceil := Nat.le_ceil (x n)
    push_cast
    linarith
  have hpUpper : (p n : ℝ) < x n + 2 := by
    dsimp [p]
    have hceil : (Nat.ceil (x n) : ℝ) < x n + 1 :=
      Nat.ceil_lt_add_one hxnonneg
    push_cast
    linarith
  have hlogx_le : x n ≤ L n ^ (K / 8) := by
    calc
      x n = |Real.log (L n)| := by
        dsimp [x]
        rw [abs_of_nonneg (Real.log_nonneg (by dsimp [L]; linarith))]
      _ ≤ |(L n) ^ (K / 8)| := by
        simpa only [L, Function.comp_apply, Real.norm_eq_abs] using hlogBound
      _ = L n ^ (K / 8) := abs_of_nonneg (Real.rpow_nonneg hLpos.le _)
  have hpow8nonneg : 0 ≤ L n ^ (K / 8) := Real.rpow_nonneg hLpos.le _
  have htwo : (↑(2 : ℕ) : ℝ) = 2 := by norm_num
  have hpow8sq : (L n ^ (K / 8)) ^ 2 = L n ^ (K / 4) := by
    calc
      (L n ^ (K / 8)) ^ 2 = L n ^ ((K / 8) * (↑(2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul_natCast hLpos.le (K / 8) 2]
      _ = L n ^ (K / 4) := by
        rw [htwo]
        congr 1
        ring
  have hpLePow4 : (p n : ℝ) ≤ L n ^ (K / 4) := by
    have hceilBound : x n + 2 ≤ (L n ^ (K / 8)) ^ 2 := by
      nlinarith [sq_nonneg (L n ^ (K / 8) - 3)]
    exact (calc
      (p n : ℝ) < x n + 2 := hpUpper
      _ ≤ (L n ^ (K / 8)) ^ 2 := hceilBound
      _ = L n ^ (K / 4) := hpow8sq).le
  have hqSq : (L n ^ (K / 4)) ^ 2 = L n ^ (K / 2) := by
    calc
      (L n ^ (K / 4)) ^ 2 = L n ^ ((K / 4) * (↑(2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul_natCast hLpos.le (K / 4) 2]
      _ = L n ^ (K / 2) := by
        rw [htwo]
        congr 1
        ring
  have hfactorial :
      ((p n).factorial : ℝ) ≤ (p n : ℝ) ^ p n := by
    exact_mod_cast Nat.factorial_le_pow (p n)
  have hfactorialPower :
      (6 * R) ^ p n * ((p n).factorial : ℝ) ≤
        (C * (p n : ℝ)) ^ p n := by
    calc
      _ ≤ (6 * R) ^ p n * (p n : ℝ) ^ p n :=
        mul_le_mul_of_nonneg_left hfactorial (by positivity)
      _ = (6 * R * (p n : ℝ)) ^ p n := by
        conv_rhs => rw [mul_pow]
      _ = (C * (p n : ℝ)) ^ p n := by simp [C, mul_assoc]
  have hCp : C ≤ L n ^ (K / 4) := le_trans (le_max_right _ _) hpow4large
  have hCmulP : C * (p n : ℝ) ≤ L n ^ (K / 2) := by
    calc
      C * (p n : ℝ) ≤ L n ^ (K / 4) * (p n : ℝ) :=
        mul_le_mul_of_nonneg_right hCp (by positivity)
      _ ≤ L n ^ (K / 4) * L n ^ (K / 4) :=
        mul_le_mul_of_nonneg_left hpLePow4 (by positivity)
      _ = (L n ^ (K / 4)) ^ 2 := by ring
      _ = L n ^ (K / 2) := hqSq
  have hpowerEq : (L n ^ (K / 2)) ^ p n =
      L n ^ (K * (p n : ℝ) / 2) := by
    calc
      (L n ^ (K / 2)) ^ p n = (L n ^ (K / 2)) ^ (p n : ℝ) := by
        rw [← Real.rpow_natCast]
      _ = L n ^ ((K / 2) * (p n : ℝ)) := by
        rw [← Real.rpow_mul hLpos.le]
      _ = L n ^ (K * (p n : ℝ) / 2) := by congr 1 <;> ring
  have hfactorialPower' :
      (6 * R) ^ p n * ((p n).factorial : ℝ) ≤
        L n ^ (K * (p n : ℝ) / 2) := by
    calc
      _ ≤ (C * (p n : ℝ)) ^ p n := hfactorialPower
      _ ≤ (L n ^ (K / 2)) ^ p n := by gcongr
      _ = L n ^ (K * (p n : ℝ) / 2) := hpowerEq
  have hmargin : D + 1 ≤ K * (p n : ℝ) / 2 := by
    have hlarge := (div_le_iff₀ hK).mp hxlarge
    have hmul := mul_le_mul_of_nonneg_left hpLower hK.le
    nlinarith
  have hexponent : 1 + K * (p n : ℝ) / 2 ≤ K * (p n : ℝ) - D := by
    linarith
  have hcharge :
      6 * (6 * R) ^ p n * ((p n).factorial : ℝ) ≤
        L n ^ (K * (p n : ℝ) - D) := by
    calc
      _ = 6 * ((6 * R) ^ p n * ((p n).factorial : ℝ)) := by ring
      _ ≤ 6 * L n ^ (K * (p n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hfactorialPower' (by norm_num)
      _ ≤ L n * L n ^ (K * (p n : ℝ) / 2) := by gcongr
      _ = (L n) ^ (1 : ℝ) * L n ^ (K * (p n : ℝ) / 2) := by simp
      _ = L n ^ (1 + K * (p n : ℝ) / 2) := by
        exact (Real.rpow_add hLpos (1 : ℝ) _).symm
      _ ≤ L n ^ (K * (p n : ℝ) - D) :=
        Real.rpow_le_rpow_of_exponent_le hLone hexponent
  simpa [exactKickUpperMomentLogOrder, p, L] using hcharge

/-- Markov's inequality turns the calibrated integer moment into the
manuscript's inverse-log tail at coordinate scale `log^K / sqrt(rank)`.  The
moment estimate is an explicit premise, supplied by the scheduled coordinate
moment theorem after its row and residual inputs have been established. -/
theorem measure_exactKickCoordinate_abs_gt_scaled_logpow_le_of_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (n r : ℕ) (D K R : ℝ) (m : ℕ)
    (hlog : 1 < Real.log (n : ℝ)) (hr : 0 < r)
    (hD : 0 < D) (hK : 0 < K) (hR : 0 < R)
    (hcharge :
      6 * (6 * R) ^ (m + 1) * ((m + 1).factorial : ℝ) ≤
        (Real.log (n : ℝ)) ^ (K * ((m + 1 : ℕ) : ℝ) - D))
    (hf : AEMeasurable
      (fun z ↦ ENNReal.ofReal (|f z| ^ ((m + 1 : ℕ) : ℝ))) μ)
    (hmoment :
      ∫⁻ z, ENNReal.ofReal (|f z| ^ ((m + 1 : ℕ) : ℝ)) ∂μ ≤
        ENNReal.ofReal (6 * ((m + 1 : ℕ) : ℝ) *
          (6 * R / Real.sqrt (r : ℝ)) ^ ((m + 1 : ℕ) : ℝ) *
          Real.Gamma ((m + 1 : ℕ) : ℝ))) :
    μ {z | (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) < |f z|} ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hlogPos : 0 < Real.log (n : ℝ) := by linarith
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hsqrtPos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrPos
  have hsqrtNe : Real.sqrt (r : ℝ) ≠ 0 := hsqrtPos.ne'
  let L : ℝ := Real.log (n : ℝ)
  let q : ℕ := m + 1
  let scale : ℝ := Real.sqrt (r : ℝ)
  let threshold : ℝ := L ^ K / scale
  have hthreshold : 0 < threshold := by
    dsimp [threshold, scale, L]
    exact div_pos (Real.rpow_pos_of_pos hlogPos K) hsqrtPos
  have hqpos : 0 < (q : ℝ) := by dsimp [q]; positivity
  have hqGamma : (q : ℝ) * Real.Gamma (q : ℝ) = (q.factorial : ℝ) := by
    dsimp [q]
    push_cast
    rw [Real.Gamma_nat_eq_factorial m]
    norm_cast
  have hscalePow :
      (6 * R / scale) ^ (q : ℝ) = (6 * R) ^ q / scale ^ q := by
    calc
      (6 * R / scale) ^ (q : ℝ) = (6 * R / scale) ^ q :=
        Real.rpow_natCast _ _
      _ = (6 * R) ^ q / scale ^ q := by rw [div_pow]
  have hmomentScalar :
      6 * (q : ℝ) * (6 * R / scale) ^ (q : ℝ) * Real.Gamma (q : ℝ) =
        (6 * (6 * R) ^ q * (q.factorial : ℝ)) / scale ^ q := by
    rw [hscalePow]
    calc
      6 * (q : ℝ) * ((6 * R) ^ q / scale ^ q) * Real.Gamma (q : ℝ) =
          (6 * (6 * R) ^ q * ((q : ℝ) * Real.Gamma (q : ℝ))) /
            scale ^ q := by ring
      _ = (6 * (6 * R) ^ q * (q.factorial : ℝ)) / scale ^ q := by
        rw [hqGamma]
  have hsubset : {z | threshold < |f z|} ⊆
      {z | ENNReal.ofReal (threshold ^ (q : ℝ)) ≤
        ENNReal.ofReal (|f z| ^ (q : ℝ))} := by
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow hthreshold.le hz.le hqpos.le
  have hthresholdMomentPos : 0 < threshold ^ (q : ℝ) :=
    Real.rpow_pos_of_pos hthreshold _
  have hmarkov := meas_ge_le_lintegral_div hf
    (ε := ENNReal.ofReal (threshold ^ (q : ℝ)))
    (ENNReal.ofReal_ne_zero_iff.mpr hthresholdMomentPos)
    ENNReal.ofReal_ne_top
  have hnum :
      6 * (6 * R) ^ q * (q.factorial : ℝ) ≤
        L ^ (K * (q : ℝ) - D) := by
    dsimp [L, q]
    simpa using hcharge
  have hden : threshold ^ (q : ℝ) =
      L ^ (K * (q : ℝ)) / scale ^ q := by
    dsimp [threshold, scale]
    calc
      (L ^ K / Real.sqrt (r : ℝ)) ^ (q : ℝ) =
          (L ^ K) ^ (q : ℝ) / (Real.sqrt (r : ℝ)) ^ (q : ℝ) :=
        Real.div_rpow (Real.rpow_nonneg hlogPos.le _) (Real.sqrt_nonneg _) _
      _ = L ^ (K * (q : ℝ)) / (Real.sqrt (r : ℝ)) ^ q := by
        rw [← Real.rpow_mul hlogPos.le, Real.rpow_natCast]
  have hsqrtPowNe : scale ^ q ≠ 0 := pow_ne_zero _ hsqrtNe
  have hLpowPos : 0 < L ^ (K * (q : ℝ)) :=
    Real.rpow_pos_of_pos hlogPos _
  have hcancel :
      ((6 * (6 * R) ^ q * (q.factorial : ℝ)) / scale ^ q) /
        (L ^ (K * (q : ℝ)) / scale ^ q) =
      (6 * (6 * R) ^ q * (q.factorial : ℝ)) / L ^ (K * (q : ℝ)) := by
    field_simp [hsqrtPowNe, hLpowPos.ne']
  have hscalar :
      (6 * (q : ℝ) * (6 * R / scale) ^ (q : ℝ) * Real.Gamma (q : ℝ)) /
          (threshold ^ (q : ℝ)) ≤ L ^ (-D) := by
    rw [hmomentScalar, hden, hcancel]
    apply (div_le_iff₀ hLpowPos).2
    rw [Real.rpow_neg hlogPos.le]
    have hpower :
        L ^ (K * (q : ℝ) - D) = L ^ (-D) * L ^ (K * (q : ℝ)) := by
      rw [← Real.rpow_add hlogPos]
      congr 1
      ring
    simpa [hpower, L, Real.rpow_neg hlogPos.le] using hnum
  calc
    μ {z | threshold < |f z|} ≤
        μ {z | ENNReal.ofReal (threshold ^ (q : ℝ)) ≤
          ENNReal.ofReal (|f z| ^ (q : ℝ))} := measure_mono hsubset
    _ ≤ (∫⁻ z, ENNReal.ofReal (|f z| ^ (q : ℝ)) ∂μ) /
        ENNReal.ofReal (threshold ^ (q : ℝ)) := hmarkov
    _ ≤ ENNReal.ofReal
        (6 * (q : ℝ) * (6 * R / scale) ^ (q : ℝ) * Real.Gamma (q : ℝ)) /
          ENNReal.ofReal (threshold ^ (q : ℝ)) := by gcongr
    _ = ENNReal.ofReal
        ((6 * (q : ℝ) * (6 * R / scale) ^ (q : ℝ) * Real.Gamma (q : ℝ)) /
          (threshold ^ (q : ℝ))) := by
      rw [ENNReal.ofReal_div_of_pos hthresholdMomentPos]
    _ ≤ ENNReal.ofReal (L ^ (-D)) := ENNReal.ofReal_le_ofReal hscalar
    _ = ENNReal.ofReal (logarithmicTailTolerance n D) := by
      simp [L, logarithmicTailTolerance, Real.rpow_neg hlogPos.le]

end

end MMNNTrain
