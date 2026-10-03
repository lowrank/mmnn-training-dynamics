import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualNormLogarithmicTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetUniformLogThreshold

/-!
# Scheduled width-free chart-energy calibration

The existing trainable-coordinate quantile is eventually bounded by two, and
the frozen residual radius has squared size `O(log log n)`.  Therefore the
physical unit-amplitude event gives the chart-field budget required by the
logarithmic uniform threshold.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- A fixed chart-energy constant for the scheduled frozen residual radius. -/
noncomputable def frozenChordJetScheduledEnergyConstant
    (target : RealTrigPolynomial) (D : ℝ) : ℝ :=
  20 * ((2 + target.coefficientSum) ^ 2 + 2 * (D + 3) + 2)

theorem frozenChordJetScheduledEnergyConstant_nonneg
    (target : RealTrigPolynomial) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ frozenChordJetScheduledEnergyConstant target D := by
  unfold frozenChordJetScheduledEnergyConstant
  positivity

/-- Deterministic comparison behind the width-free scheduled chart budget. -/
theorem frozenChordJet_residualCap_sq_scheduled_bound
    (target : RealTrigPolynomial) {D B t R : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hBtwo : B ≤ 2)
    (ht : 1 ≤ t) (hR : 0 ≤ R)
    (hRsq : R ^ 2 = 2 * ((D + 3) * t + 1 / 3)) :
    10 * (B + target.coefficientSum + R) ^ 2 ≤
      3 * (frozenChordJetScheduledEnergyConstant target D * t + 1) := by
  let a : ℝ := 2 + target.coefficientSum
  have ha : 0 ≤ a := by dsimp only [a]; exact add_nonneg (by norm_num) target.coefficientSum_nonneg
  have hb : 0 ≤ B + target.coefficientSum := add_nonneg hB target.coefficientSum_nonneg
  have hba : B + target.coefficientSum ≤ a := by dsimp only [a]; linarith
  have hsum : (B + target.coefficientSum + R) ^ 2 ≤ (a + R) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hba)
      (add_nonneg (add_nonneg hb ha) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR))]
  have hsquare : (a + R) ^ 2 ≤ 2 * a ^ 2 + 2 * R ^ 2 := by
    nlinarith [sq_nonneg (a - R)]
  have hat : 0 ≤ a ^ 2 * (t - 1) := mul_nonneg (sq_nonneg _) (by linarith)
  have hDt : 0 ≤ (D + 3) * t := mul_nonneg (by linarith) (by linarith)
  have hC : frozenChordJetScheduledEnergyConstant target D =
      20 * (a ^ 2 + 2 * (D + 3) + 2) := rfl
  rw [hC, hRsq] at *
  nlinarith

/-- The scheduled residual cap fits a fixed `log log n` chart-energy budget. -/
theorem eventually_frozenChordJet_scheduledEnergyCalibration
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let qEntry := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r qEntry
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      10 * residualCap ^ 2 ≤
        3 * (frozenChordJetScheduledEnergyConstant target D *
          Real.log (Real.log (n : ℝ)) + 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlogn : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards
    [eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
      (R := R) (D := D + 5) (by linarith),
     hlog.eventually (eventually_ge_atTop 1),
     hlogn.eventually (eventually_gt_atTop 1)]
      with n hBtwo ht hlogn
  dsimp only
  exact frozenChordJet_residualCap_sq_scheduled_bound target hD
    (Real.sqrt_nonneg _) hBtwo ht
    (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
    (frozenResidualNormLogarithmicRadius_sq (by linarith) hlogn)

#print axioms eventually_frozenChordJet_scheduledEnergyCalibration

end

end MMNNTrain
