import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeEnergyShellLogThreshold
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationPhysicalAmplitudeEnergyShell
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Inverse-log tail for a square-root-logarithmic amplitude shell
-/

namespace MMNNTrain

open Filter Topology MeasureTheory

noncomputable section

private theorem eventually_two_div_sqrt_width_lt_inverseLog (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      2 / Real.sqrt (n : ℝ) < (Real.log (n : ℝ)) ^ (-D) := by
  have hsmallBase :=
    (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hsmall := hsmallBase.const_mul_left 3
  filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop 1] with n hbound hn
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hn)
  have hpow : 0 < (Real.log (n : ℝ)) ^ D := Real.rpow_pos_of_pos hlog D
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hbound' : 3 * (Real.log (n : ℝ)) ^ D ≤ Real.sqrt (n : ℝ) := by
    calc
      3 * (Real.log (n : ℝ)) ^ D ≤
          |3 * (Real.log (n : ℝ)) ^ D| := le_abs_self _
      _ ≤ |Real.sqrt (n : ℝ)| := by
        simpa only [Function.comp_apply, Real.norm_eq_abs,
          Real.sqrt_eq_rpow] using hbound
      _ = Real.sqrt (n : ℝ) := abs_of_pos hsqrt
  rw [Real.rpow_neg hlog.le, ← one_div]
  exact (div_lt_div_iff₀ hsqrt hpow).mpr (by nlinarith)

/-- The shell failure has a fifth-power width tail. -/
theorem initialization_standardizedAmplitudeEnergyShell_logThreshold_failure_le
    (n r : ℕ) (hn : 1 < n) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationStandardizedOutputAmplitudeEnergyShellEvent n r
          (standardizedAmplitudeEnergyShellLogThreshold n))ᶜ ≤
      2 / (n : ℝ) ^ 5 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hB : 0 ≤ standardizedAmplitudeEnergyShellLogThreshold n :=
    Real.sqrt_nonneg _
  have hBsq : standardizedAmplitudeEnergyShellLogThreshold n ^ 2 =
      4 * Real.log (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have htail := initialization_standardizedOutputAmplitudeEnergyShell_compl_measure_le
    n r (by omega) hB
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hBsq] at htail
  have hexp : Real.exp (-(4 * Real.log (n : ℝ)) /
      (2 * (1 / 3 : ℝ))) = ((n : ℝ) ^ 6)⁻¹ := by
    calc
      Real.exp (-(4 * Real.log (n : ℝ)) / (2 * (1 / 3 : ℝ))) =
          Real.exp (Real.log (n : ℝ) * (-(6 : ℝ))) := by congr 1; ring
      _ = (n : ℝ) ^ (-(6 : ℝ)) :=
        (Real.rpow_def_of_pos hnreal _).symm
      _ = ((n : ℝ) ^ 6)⁻¹ := by rw [Real.rpow_neg hnreal.le]; norm_num
  rw [hexp] at htail
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationStandardizedOutputAmplitudeEnergyShellEvent n r
            (standardizedAmplitudeEnergyShellLogThreshold n))ᶜ ≤
        (n : ℝ) * (2 * ((n : ℝ) ^ 6)⁻¹) := htail
    _ = 2 / (n : ℝ) ^ 5 := by field_simp

/-- Uniformly over every hidden-rank schedule, the explicit logarithmic
amplitude shell fails with at most any prescribed inverse-logarithmic rate. -/
theorem eventually_standardizedAmplitudeEnergyShell_logThreshold_failure_le_inverseLog
    (R D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationStandardizedOutputAmplitudeEnergyShellEvent n r
            (standardizedAmplitudeEnergyShellLogThreshold n))ᶜ ≤
        (Real.log (n : ℝ)) ^ (-D) := by
  have hrate := eventually_two_div_sqrt_width_lt_inverseLog D
  filter_upwards [hrate, eventually_gt_atTop 1] with n hrate hn
  let r := logarithmicHiddenRank R n
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt hn)
  have hroot : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnOne) (Nat.cast_nonneg n)]
    nlinarith [Real.sq_sqrt hnreal.le, Real.sqrt_nonneg (n : ℝ)]
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ 5 := by
    calc
      (n : ℝ) = (n : ℝ) ^ 1 := by ring
      _ ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ hnOne (by omega)
  have hcompare : 2 / (n : ℝ) ^ 5 ≤ 2 / Real.sqrt (n : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hnreal)
    exact hroot.trans hpow
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationStandardizedOutputAmplitudeEnergyShellEvent n r
            (standardizedAmplitudeEnergyShellLogThreshold n))ᶜ ≤
        2 / (n : ℝ) ^ 5 :=
      initialization_standardizedAmplitudeEnergyShell_logThreshold_failure_le n r hn
    _ ≤ 2 / Real.sqrt (n : ℝ) := hcompare
    _ ≤ (Real.log (n : ℝ)) ^ (-D) := hrate.le

/-- Exponential concentration of the physical amplitude norm implies every
fixed polynomial width-tail budget for the unit shell used in the manuscript. -/
theorem eventually_standardizedAmplitudeEnergyShell_one_failure_le_inverseWidthPow
    (R D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationStandardizedOutputAmplitudeEnergyShellEvent n r 1)ᶜ ≤
        ((n : ℝ) ^ D)⁻¹ := by
  have hdecay : Tendsto (fun x : ℝ ↦
      x ^ D * Real.exp (-(1 / 4 : ℝ) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero D (1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 4)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ D * Real.exp (-(1 / 4 : ℝ) * (n : ℝ)) < 1 :=
    (hdecay.comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds zero_lt_one)
  filter_upwards [hsmall, eventually_ge_atTop 1] with n hsmall hn
  let r := logarithmicHiddenRank R n
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hp : 0 < (n : ℝ) ^ D := Real.rpow_pos_of_pos hnreal D
  have hscalar : Real.exp (-(n : ℝ) / 4) < ((n : ℝ) ^ D)⁻¹ := by
    have hlt : Real.exp (-(n : ℝ) / 4) < 1 / ((n : ℝ) ^ D) :=
      (lt_div_iff₀ hp).2 (by
        simpa only [show -(1 / 4 : ℝ) * (n : ℝ) = -(n : ℝ) / 4 by ring,
          mul_comm] using hsmall)
    simpa only [one_div] using hlt
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationStandardizedOutputAmplitudeEnergyShellEvent n r 1)ᶜ ≤
        Real.exp (-(n : ℝ) / 4) :=
      initialization_standardizedOutputAmplitudeEnergyShell_one_compl_measureReal_le_exp_neg_width_div_four
        n r (by omega)
    _ ≤ ((n : ℝ) ^ D)⁻¹ := hscalar.le

#print axioms eventually_standardizedAmplitudeEnergyShell_logThreshold_failure_le_inverseLog
#print axioms eventually_standardizedAmplitudeEnergyShell_one_failure_le_inverseWidthPow

end

end MMNNTrain
