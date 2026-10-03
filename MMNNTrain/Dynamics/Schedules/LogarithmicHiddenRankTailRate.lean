import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank
import MMNNTrain.Scaffold.Analysis.Asymptotics.PolynomialExponentialNatDecay

/-!
Scalar decay estimates for the manuscript logarithmic hidden-rank schedule.
They convert exponential rank charges into inverse-logarithmic width charges
despite a fixed polynomial mesh multiplicity.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

private theorem tendsto_logarithmicPower_mul_exp_neg_log_sq
    (c D : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ)) ^ D * Real.exp (-(c / 2 * (Real.log (n : ℝ)) ^ 2)))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsquare : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hlog
  have hbase : Tendsto (fun x : ℝ ↦ x ^ (D / 2) * Real.exp (-(c / 2 * x)))
      atTop (𝓝 0) :=
    by
      simpa only [neg_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D / 2) (c / 2) (by linarith)
  apply (hbase.comp hsquare).congr'
  filter_upwards [hlog.eventually (eventually_ge_atTop 0)] with n hn
  have hpow : ((Real.log (n : ℝ)) ^ 2) ^ (D / 2) = (Real.log (n : ℝ)) ^ D := by
    calc
      ((Real.log (n : ℝ)) ^ 2) ^ (D / 2) =
          (Real.log (n : ℝ)) ^ ((2 : ℕ) * (D / 2)) := by
        rw [Real.rpow_natCast_mul hn 2]
      _ = (Real.log (n : ℝ)) ^ D := by
        congr 1
        ring
  change ((Real.log (n : ℝ)) ^ 2) ^ (D / 2) *
      Real.exp (-(c / 2 * (Real.log (n : ℝ)) ^ 2)) = _
  rw [hpow]

/-- A polynomial width factor times a square-log exponential charge obeys
every fixed inverse-logarithmic tolerance. -/
theorem eventually_natCast_pow_mul_exp_neg_log_sq_lt_logarithmicTailTolerance
    (K c D : ℝ) (k : ℕ) (hK : 0 ≤ K) (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ) ^ k * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2))) <
        logarithmicTailTolerance n D := by
  have htail := tendsto_logarithmicPower_mul_exp_neg_log_sq c D hc
  have hKone : 0 < K + 1 := by linarith
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ D *
          Real.exp (-(c / 2 * (Real.log (n : ℝ)) ^ 2)) < 1 / (K + 1) :=
    htail.eventually (Iio_mem_nhds (div_pos zero_lt_one hKone))
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop,
      max 1 (2 * (k : ℝ) / c) ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop 1, hsmall, hlarge] with n hn hsmall hlarge
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogNonneg : 0 ≤ Real.log (n : ℝ) := hlogPos.le
  have hlinear : 2 * (k : ℝ) / c ≤ Real.log (n : ℝ) :=
    (le_max_right _ _).trans hlarge
  have hscaled : 2 * (k : ℝ) ≤ c * Real.log (n : ℝ) :=
    by simpa only [mul_comm] using (div_le_iff₀ hc).mp hlinear
  have hscaledLog := mul_le_mul_of_nonneg_right hscaled hlogNonneg
  have hquadratic : (k : ℝ) * Real.log (n : ℝ) ≤
      c / 2 * (Real.log (n : ℝ)) ^ 2 := by
    nlinarith
  have hpow : (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.exp_log hnReal, ← Real.exp_nat_mul]
    rw [Real.log_exp]
  have hcharge : (n : ℝ) ^ k * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)) ≤
      Real.exp (-(c / 2 * (Real.log (n : ℝ)) ^ 2)) := by
    rw [hpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have htailNonneg : 0 ≤ (Real.log (n : ℝ)) ^ D *
      Real.exp (-(c / 2 * (Real.log (n : ℝ)) ^ 2)) := by
    positivity
  have hscaledTail : (K + 1) *
      ((Real.log (n : ℝ)) ^ D *
        Real.exp (-(c / 2 * (Real.log (n : ℝ)) ^ 2))) < 1 := by
    have h := (lt_div_iff₀ hKone).mp hsmall
    nlinarith
  have hKtail : K * ((Real.log (n : ℝ)) ^ D *
      Real.exp (-(c / 2 * (Real.log (n : ℝ)) ^ 2))) < 1 := by
    nlinarith
  have hproduct : (K * ((n : ℝ) ^ k *
      Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)))) * (Real.log (n : ℝ)) ^ D < 1 := by
    calc
      (K * ((n : ℝ) ^ k * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)))) *
          (Real.log (n : ℝ)) ^ D =
          K * ((Real.log (n : ℝ)) ^ D *
            ((n : ℝ) ^ k * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)))) := by
        ring
      _ ≤ K * ((Real.log (n : ℝ)) ^ D *
          Real.exp (-(c / 2 * (Real.log (n : ℝ)) ^ 2))) := by
        gcongr
      _ < 1 := hKtail
  unfold logarithmicTailTolerance
  rw [Real.rpow_neg hlogNonneg, ← one_div]
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hlogPos D)).2 (by
    simpa only [mul_assoc] using hproduct)

/-- The manuscript logarithmic hidden rank converts every fixed exponential
rank charge, even after a polynomial width factor, to an inverse-log tail. -/
theorem eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
    {R : ℝ} (hR : 2 ≤ R) (K c D : ℝ) (k : ℕ)
    (hK : 0 ≤ K) (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ) ^ k *
        Real.exp (-(c * (logarithmicHiddenRank R n : ℝ)))) < logarithmicTailTolerance n D := by
  filter_upwards [
    eventually_natCast_pow_mul_exp_neg_log_sq_lt_logarithmicTailTolerance
      K c D k hK hc hD,
    eventually_logarithmicHiddenRank_cast_ge_log_sq hR] with n hrate hrank
  calc
    K * ((n : ℝ) ^ k * Real.exp (-(c * (logarithmicHiddenRank R n : ℝ)))) ≤
        K * ((n : ℝ) ^ k * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2))) := by
      apply mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (pow_nonneg (Nat.cast_nonneg n) k)) hK
    _ < logarithmicTailTolerance n D := hrate

/-- Every fixed logarithmic rank exponent has an eventual linear width upper
bound.  This coarse estimate is sufficient for the all-hidden-row energy
tail, whose cutoff has exponential width decay. -/
theorem eventually_logarithmicHiddenRank_cast_le_two_mul {R : ℝ} :
    ∀ᶠ n : ℕ in atTop,
      (logarithmicHiddenRank R n : ℝ) ≤ 2 * (n : ℝ) := by
  have hsmall :=
    (isLittleO_log_rpow_rpow_atTop R (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ n : ℕ in atTop, |(Real.log (n : ℝ)) ^ R| ≤ (n : ℝ) := by
    filter_upwards [hsmall.eventuallyLE] with n hn
    calc
      |(Real.log (n : ℝ)) ^ R| ≤ |((n : ℝ) ^ (1 : ℝ))| := by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hn
      _ = (n : ℝ) := by rw [Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg n)]
  filter_upwards [eventually_ge_atTop 1, hbound] with n hn hbound
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnReal
  have hpow : (Real.log (n : ℝ)) ^ R ≤ (n : ℝ) := by
    calc
      (Real.log (n : ℝ)) ^ R ≤ |(Real.log (n : ℝ)) ^ R| := le_abs_self _
      _ ≤ (n : ℝ) := hbound
  unfold logarithmicHiddenRank
  have hceil : (Nat.ceil ((Real.log (n : ℝ)) ^ R) : ℝ) <
      (Real.log (n : ℝ)) ^ R + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg hlog _)
  nlinarith

/-- The all-hidden-row energy charge at width cutoff is below every fixed
inverse-logarithmic budget at the manuscript logarithmic rank. -/
theorem eventually_logarithmicHiddenRank_widthEnergyCharge_lt_logarithmicTailTolerance
    (R D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
        Real.exp (-(3 * (n : ℝ) / 2)) < logarithmicTailTolerance n D := by
  have hrate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    4 (3 / 2) D 2 (by norm_num) (by norm_num) hD
  filter_upwards [eventually_ge_atTop 1,
    eventually_logarithmicHiddenRank_cast_le_two_mul (R := R), hrate] with n hn hrank hrate
  have hnReal : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hscale : 2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) ≤
      4 * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hrank hnReal
    nlinarith
  calc
    2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
        Real.exp (-(3 * (n : ℝ) / 2)) ≤
        (4 * (n : ℝ) ^ 2) * Real.exp (-(3 * (n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
    _ = 4 * ((n : ℝ) ^ 2 * Real.exp (-(3 / 2 * (n : ℝ)))) := by ring
    _ < logarithmicTailTolerance n D := by simpa only [neg_mul] using hrate

/-- A fixed nonnegative prefactor is absorbed by the logarithmic-rank
width-cutoff all-hidden-row energy charge. -/
theorem eventually_const_mul_logarithmicHiddenRank_widthEnergyCharge_lt
    (R K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      K * (2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
        Real.exp (-(3 * (n : ℝ) / 2))) < logarithmicTailTolerance n D := by
  have hrate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    (4 * K) (3 / 2) D 2 (by positivity) (by norm_num) hD
  filter_upwards [eventually_logarithmicHiddenRank_cast_le_two_mul (R := R), hrate]
    with n hrank hrate
  have hscale : K * (2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ)) ≤
      4 * K * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hrank (Nat.cast_nonneg n)
    nlinarith
  calc
    K * (2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
        Real.exp (-(3 * (n : ℝ) / 2))) =
        (K * (2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ))) *
          Real.exp (-(3 * (n : ℝ) / 2)) := by ring
    _ ≤ (4 * K * (n : ℝ) ^ 2) * Real.exp (-(3 * (n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
    _ = (4 * K) * ((n : ℝ) ^ 2 * Real.exp (-(3 / 2 * (n : ℝ)))) := by ring
    _ < logarithmicTailTolerance n D := by simpa only [neg_mul] using hrate

/-- At every fixed logarithmic rank exponent, the width-cutoff all-hidden-row
energy charge tends to zero. -/
theorem tendsto_logarithmicHiddenRank_widthEnergyCharge_zero (R : ℝ) :
    Tendsto (fun n : ℕ ↦
      2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
        Real.exp (-(3 * (n : ℝ) / 2))) atTop (𝓝 0) := by
  have hbase := tendsto_natCast_pow_mul_exp_neg_mul_atTop_nhds_zero 2
    (by norm_num : (0 : ℝ) < 3 / 2)
  have hupper : Tendsto (fun n : ℕ ↦
      4 * ((n : ℝ) ^ 2 * Real.exp (-(3 / 2 * (n : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hbase : Tendsto (fun n : ℕ ↦
        (4 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(3 / 2 * (n : ℝ)))))
          atTop (𝓝 ((4 : ℝ) * 0)))
  apply squeeze_zero'
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)] with n hrank
    have hscale : 2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) ≤
        4 * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hrank (Nat.cast_nonneg n)
      nlinarith
    calc
      2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
          Real.exp (-(3 * (n : ℝ) / 2)) ≤
          (4 * (n : ℝ) ^ 2) * Real.exp (-(3 * (n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
      _ = 4 * ((n : ℝ) ^ 2 * Real.exp (-(3 / 2 * (n : ℝ)))) := by ring
  · exact hupper

/-- One additional inverse-logarithmic power absorbs every fixed nonnegative
scalar prefactor. -/
theorem eventually_const_mul_logarithmicTailTolerance_succ_lt
    (K D : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      K * logarithmicTailTolerance n (D + 1) < logarithmicTailTolerance n D := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_gt_atTop (K + 1))] with n hn
  have hlogPos : 0 < Real.log (n : ℝ) := by linarith
  have hKlt : K < Real.log (n : ℝ) := by linarith
  have hdiv : K * (Real.log (n : ℝ))⁻¹ < 1 := by
    rw [show K * (Real.log (n : ℝ))⁻¹ = K / Real.log (n : ℝ) by ring]
    exact (div_lt_one₀ hlogPos).mpr hKlt
  unfold logarithmicTailTolerance
  rw [show -(D + 1) = -D + (-1 : ℝ) by ring, Real.rpow_add hlogPos,
    Real.rpow_neg_one]
  calc
    K * ((Real.log (n : ℝ)) ^ (-D) * (Real.log (n : ℝ))⁻¹) =
        (Real.log (n : ℝ)) ^ (-D) * (K * (Real.log (n : ℝ))⁻¹) := by ring
    _ < (Real.log (n : ℝ)) ^ (-D) * 1 :=
      mul_lt_mul_of_pos_left hdiv (Real.rpow_pos_of_pos hlogPos _)
    _ = (Real.log (n : ℝ)) ^ (-D) := by ring

end

end MMNNTrain
