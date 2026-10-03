import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationProjectedRowNetScaleBudget
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedProjectionErrorScale

/-!
# Sample-covariance net threshold at logarithmic hidden rank

An inverse-width failure allocation is already cheap enough for the finite
sphere net at logarithmic hidden rank. The resulting projected-row threshold
is at most `n/(2r)` eventually, with no row-energy logarithm.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The mesh cardinality and inverse-width failure logarithm fit the
one-fortieth sample-count budget at logarithmic hidden rank. -/
theorem eventually_projectedRowNet_size_condition (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) +
        Real.log (((n : ℝ)⁻¹)⁻¹) ≤ (n : ℝ) / 40 := by
  have hrank := eventually_logarithmicHiddenRank_cast_le_fortiethPower R
  have hlogSmall :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    filter_upwards [hlogSmall.eventuallyLE, eventually_ge_atTop 1] with n hsmall hn
    have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlognonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn)
    calc
      Real.log (n : ℝ) = |Real.log (n : ℝ)| := (abs_of_nonneg hlognonneg).symm
      _ ≤ |(n : ℝ) ^ ((1 : ℝ) / 20)| := by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hsmall
      _ = (n : ℝ) ^ ((1 : ℝ) / 20) :=
        abs_of_nonneg (Real.rpow_nonneg hnnonneg _)
  have hpower : ∀ᶠ n : ℕ in atTop,
      (400 : ℝ) ≤ (n : ℝ) ^ ((19 : ℝ) / 20) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (19 : ℝ) / 20)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 400)
  filter_upwards [hrank, hlog, hpower, eventually_ge_atTop 2] with
    n hrank hlog hpower hn
  let r := logarithmicHiddenRank R n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrnonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hxnonneg : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := Real.rpow_nonneg hnpos.le _
  have hlogbase : Real.log ((8 * r + 1 : ℕ) : ℝ) ≤ 8 * (r : ℝ) := by
    have hbasepos : (0 : ℝ) < ((8 * r + 1 : ℕ) : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos hbasepos
    calc
      Real.log ((8 * r + 1 : ℕ) : ℝ) ≤ ((8 * r + 1 : ℕ) : ℝ) - 1 := h
      _ = 8 * (r : ℝ) := by push_cast; ring
  have hrankSq : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    calc
      (r : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 :=
        pow_le_pow_left₀ hrnonneg hrank 2
      _ = (n : ℝ) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
        norm_num
  have hnetlog : (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) ≤
      8 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
    calc
      (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) ≤
          (r : ℝ) * (8 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogbase hrnonneg
      _ = 8 * (r : ℝ) ^ 2 := by ring
      _ ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 20) := by gcongr
  have hgrowth : 9 * (n : ℝ) ^ ((1 : ℝ) / 20) ≤ (n : ℝ) / 40 := by
    have hmult := mul_le_mul_of_nonneg_right hpower
      (Real.rpow_nonneg hnpos.le ((1 : ℝ) / 20))
    have hpowmul :
        (n : ℝ) ^ ((19 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) = (n : ℝ) := by
      rw [← Real.rpow_add hnpos]
      norm_num
    rw [hpowmul] at hmult
    nlinarith
  change (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) +
    Real.log (((n : ℝ)⁻¹)⁻¹) ≤ (n : ℝ) / 40
  rw [inv_inv]
  linarith

/-- Any fixed polynomial failure allocation still fits the finite-net
logarithm budget at logarithmic hidden rank. -/
theorem eventually_projectedRowNet_size_condition_power_failure
    (R D : ℝ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) +
        D * Real.log (n : ℝ) ≤ (n : ℝ) / 40 := by
  have hrank := eventually_logarithmicHiddenRank_cast_le_fortiethPower R
  have hlogSmall :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    filter_upwards [hlogSmall.eventuallyLE, eventually_ge_atTop 1] with n hsmall hn
    have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlognonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn)
    calc
      Real.log (n : ℝ) = |Real.log (n : ℝ)| := (abs_of_nonneg hlognonneg).symm
      _ ≤ |(n : ℝ) ^ ((1 : ℝ) / 20)| := by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hsmall
      _ = (n : ℝ) ^ ((1 : ℝ) / 20) :=
        abs_of_nonneg (Real.rpow_nonneg hnnonneg _)
  have hpower : ∀ᶠ n : ℕ in atTop,
      40 * (8 + D) ≤ (n : ℝ) ^ ((19 : ℝ) / 20) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (19 : ℝ) / 20)).comp
      tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (40 * (8 + D)))
  filter_upwards [hrank, hlog, hpower, eventually_ge_atTop 2] with
    n hrank hlog hpower hn
  let r := logarithmicHiddenRank R n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrnonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hlogbase : Real.log ((8 * r + 1 : ℕ) : ℝ) ≤ 8 * (r : ℝ) := by
    have hbasepos : (0 : ℝ) < ((8 * r + 1 : ℕ) : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos hbasepos
    calc
      Real.log ((8 * r + 1 : ℕ) : ℝ) ≤ ((8 * r + 1 : ℕ) : ℝ) - 1 := h
      _ = 8 * (r : ℝ) := by push_cast; ring
  have hrankSq : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    calc
      (r : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 :=
        pow_le_pow_left₀ hrnonneg hrank 2
      _ = (n : ℝ) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
        norm_num
  have hnetlog : (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) ≤
      8 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
    calc
      (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) ≤
          (r : ℝ) * (8 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogbase hrnonneg
      _ = 8 * (r : ℝ) ^ 2 := by ring
      _ ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 20) := by gcongr
  have hpowmul :
      (n : ℝ) ^ ((19 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) = n := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hbudget : 40 * (8 + D) * (n : ℝ) ^ ((1 : ℝ) / 20) ≤ n := by
    calc
      40 * (8 + D) * (n : ℝ) ^ ((1 : ℝ) / 20) ≤
          (n : ℝ) ^ ((19 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_right hpower (Real.rpow_nonneg hnpos.le _)
      _ = n := hpowmul
  change (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) +
    D * Real.log (n : ℝ) ≤ (n : ℝ) / 40
  have hDlog : D * Real.log (n : ℝ) ≤ D * (n : ℝ) ^ ((1 : ℝ) / 20) :=
    mul_le_mul_of_nonneg_left hlog hD.le
  nlinarith

/-- On the literal logarithmic-rank schedule an inverse-width tail budget
already gives the half-covariance-scale finite-net threshold. -/
theorem eventually_projectedRowNet_threshold_le_half_div (R : ℝ) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      initializationOuterWeightProjectedEnergyNetThreshold n r (n : ℝ)⁻¹ ≤
        (n : ℝ) / (2 * (r : ℝ)) := by
  have hsize := eventually_projectedRowNet_size_condition R
  have hrankPos : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually
      (eventually_gt_atTop 0)
  filter_upwards [hsize, hrankPos, eventually_ge_atTop 2] with n hsize hr hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact initializationOuterWeightProjectedEnergyNetThreshold_le_half_div_of_size
    n (logarithmicHiddenRank R n) hr (inv_pos.mpr hnpos) hsize

/-- The half-covariance net threshold also holds when the net failure budget
is any fixed inverse power of the sample count. -/
theorem eventually_projectedRowNet_threshold_le_half_div_power_failure
    (R D : ℝ) (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D)) ≤
        (n : ℝ) / (2 * (r : ℝ)) := by
  have hsize := eventually_projectedRowNet_size_condition_power_failure R D hD
  have hrankPos : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually
      (eventually_gt_atTop 0)
  filter_upwards [hsize, hrankPos, eventually_ge_atTop 2] with n hsize hr hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ : 0 < (n : ℝ) ^ (-D) := Real.rpow_pos_of_pos hnpos _
  have hlogδ : Real.log (((n : ℝ) ^ (-D))⁻¹) = D * Real.log (n : ℝ) := by
    rw [Real.rpow_neg hnpos.le, inv_inv, Real.log_rpow hnpos]
  apply initializationOuterWeightProjectedEnergyNetThreshold_le_half_div_of_size
    n (logarithmicHiddenRank R n) hr hδ
  simpa [hlogδ] using hsize

end

end MMNNTrain
