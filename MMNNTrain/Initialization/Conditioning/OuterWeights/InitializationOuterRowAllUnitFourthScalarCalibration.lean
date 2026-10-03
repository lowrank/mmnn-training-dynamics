import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowAllUnitFourthTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowEnergyTailCalibration

/-!
# Explicit two-charge calibration for the all-unit outer-row fourth tail

The row-norm and sphere-grid Hoeffding charges each receive half of a
prescribed failure budget. The resulting fourth-moment level has the exact
Gaussian baseline plus a square-root-width logarithmic tolerance.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The row-norm threshold is the square root of the existing calibrated
squared-energy threshold. -/
def outerRowFourthTruncationThreshold (n r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (initializationAllOuterWeightRowEnergyThreshold n r δ)

/-- The sphere-grid Hoeffding tolerance for the other half of the failure
budget. -/
def outerRowFourthNetTolerance (n r : ℕ) (δ : ℝ) : ℝ :=
  outerRowFourthTruncationThreshold n r δ ^ 4 *
    Real.sqrt (((n : ℝ) / 2) *
      Real.log (2 * (((8 * r + 1) ^ r : ℕ) : ℝ) / δ))

/-- Both charges in the all-unit fourth-tail theorem fit the prescribed
failure budget at the explicit truncation and net thresholds. -/
theorem initializationOuterRowAllUnitFourthBadEvent_measureReal_le_calibrated
    (n r : ℕ) (hn : n ≠ 0) (hr : 16 ≤ r)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterRowAllUnitFourthBadEvent n r
        (outerRowFourthNetTolerance n r δ)) ≤ δ := by
  let τ := initializationAllOuterWeightRowEnergyThreshold n r δ
  let T := outerRowFourthTruncationThreshold n r δ
  let G : ℝ := (((8 * r + 1) ^ r : ℕ) : ℝ)
  let Q : ℝ := 2 * G / δ
  let L : ℝ := Real.log Q
  let ε := outerRowFourthNetTolerance n r δ
  have hrne : r ≠ 0 := by omega
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hrReal : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrne)
  have hG : 1 ≤ G := by
    dsimp [G]
    exact_mod_cast Nat.one_le_pow' r (8 * r)
  have hGpos : 0 < G := lt_of_lt_of_le (by norm_num) hG
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    apply (le_div_iff₀ hδ).mpr
    have htwo : 1 ≤ 2 * G := by linarith
    simpa only [one_mul] using hδone.trans htwo
  have hQpos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have hL : 0 ≤ L := Real.log_nonneg hQ
  have hnOne : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hrOne : (1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show 1 ≤ r by omega)
  have hprodOne : (1 : ℝ) ≤ (n : ℝ) * (r : ℝ) :=
    one_le_mul_of_one_le_of_one_le hnOne hrOne
  have hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ) := by
    have hfour : 1 ≤ 4 * (n : ℝ) * (r : ℝ) := by
      nlinarith [hprodOne]
    exact hδone.trans hfour
  have hτ : 0 ≤ τ :=
    initializationAllOuterWeight_rowEnergyThreshold_nonneg n r hn hrne hδ hδle
  have hτpos : 0 < τ := by
    dsimp [τ, initializationAllOuterWeightRowEnergyThreshold]
    have hratio : 1 < 4 * (n : ℝ) * (r : ℝ) / δ := by
      apply (lt_div_iff₀ hδ).mpr
      nlinarith [hprodOne]
    exact mul_pos (by norm_num) (Real.log_pos hratio)
  have hT : 0 < T := by
    dsimp [T, outerRowFourthTruncationThreshold]
    exact Real.sqrt_pos.2 hτpos
  have hTsq : T ^ 2 = τ := by
    dsimp [T, outerRowFourthTruncationThreshold]
    exact Real.sq_sqrt hτ
  have hε : 0 ≤ ε := by
    dsimp [ε, outerRowFourthNetTolerance]
    positivity
  have hvariance :
      (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ) = T ^ 8 / 4 := by
    unfold boundedIntervalSubgaussianVariance
    have hfour : 0 ≤ T ^ 4 := by positivity
    simp only [sub_zero, NNReal.coe_pow, NNReal.coe_div]
    change (‖T ^ 4‖ / 2) ^ 2 = T ^ 8 / 4
    rw [Real.norm_eq_abs, abs_of_nonneg hfour]
    ring
  have hεsq : ε ^ 2 = T ^ 8 * ((n : ℝ) / 2 * L) := by
    change (T ^ 4 * Real.sqrt ((n : ℝ) / 2 * L)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hL)]
    ring
  have hdenom : 0 < 2 * (n : ℝ) *
      (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ) := by
    rw [hvariance]
    positivity
  have hexponent :
      ε ^ 2 / (2 * (n : ℝ) *
        (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ)) = L := by
    rw [hεsq, hvariance]
    have hTne : T ≠ 0 := ne_of_gt hT
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnReal
    field_simp
    ring
  have hgrid : G * Real.exp (-ε ^ 2 /
      (2 * (n : ℝ) *
        (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ))) = δ / 2 := by
    rw [show -ε ^ 2 /
      (2 * (n : ℝ) * (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ)) =
        -(ε ^ 2 /
          (2 * (n : ℝ) * (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ))) by ring,
      hexponent]
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log hQpos]
    dsimp [Q]
    field_simp
  have hrow : 2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * T ^ 2 / 2)) =
      δ / 2 := by
    rw [hTsq]
    exact initializationAllOuterWeight_rowEnergyTail_charge_eq_half_failureBudget
      n r hn hrne hδ
  have htail := initializationOuterRowAllUnitFourthBadEvent_measureReal_le
    n r hr T ε hT.le hε
  change _ ≤ G * Real.exp (-ε ^ 2 /
      (2 * (n : ℝ) *
        (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ))) +
      2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * T ^ 2 / 2)) at htail
  rw [hgrid, hrow] at htail
  have hsum : δ / 2 + δ / 2 = δ := by ring
  rw [hsum] at htail
  simpa only [ε] using htail

/-- The explicit calibration can spend an inverse-logarithmic failure budget
at every width with `log n > 1`; no asymptotic selection is required. -/
theorem initializationOuterRowAllUnitFourthBadEvent_measureReal_le_inverseLog
    (n r : ℕ) (hn : n ≠ 0) (hr : 16 ≤ r)
    (D : ℝ) (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterRowAllUnitFourthBadEvent n r
        (outerRowFourthNetTolerance n r ((Real.log (n : ℝ)) ^ (-D)))) ≤
      (Real.log (n : ℝ)) ^ (-D) := by
  have hbase : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog
  have hδpos : 0 < (Real.log (n : ℝ)) ^ (-D) :=
    Real.rpow_pos_of_pos hbase _
  have hδone : (Real.log (n : ℝ)) ^ (-D) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog.le (neg_nonpos.mpr hD)
  exact initializationOuterRowAllUnitFourthBadEvent_measureReal_le_calibrated
    n r hn hr hδpos hδone

#print axioms initializationOuterRowAllUnitFourthBadEvent_measureReal_le_calibrated
#print axioms initializationOuterRowAllUnitFourthBadEvent_measureReal_le_inverseLog

end

end MMNNTrain
