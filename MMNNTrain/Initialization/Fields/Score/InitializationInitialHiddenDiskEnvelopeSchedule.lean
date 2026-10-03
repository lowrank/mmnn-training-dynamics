import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskEnvelopeFinite
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule

/-!
# Manuscript-schedule initial hidden disk envelope

The radius-two disk event needs only a width-sized lattice. At logarithmic
hidden rank and inverse-log failure budget its calibrated full-hidden
envelope is at most a fixed multiple of `log n` eventually.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The calibrated full-hidden disk envelope has logarithmic size on the
manuscript rank schedule, with disk lattice size exactly `n`. -/
theorem eventually_calibratedInitialHiddenDiskEnvelope_le_log_width
    {R : ℝ} (hR : 0 < R) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
        (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ) ≤
          initialHiddenDiskEnvelopeLogConstant * Real.log (n : ℝ) := by
  have hlogTendsto : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 16, hrank,
    eventually_logarithmicHiddenRank_cast_le_two_mul (R := R),
    eventually_abs_log_rpow_le_width D,
    hlogTendsto.eventually (eventually_ge_atTop 1)] with
      n hn hrank hrankUpper hlogPower hlog
  dsimp only
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  have hn1 : 1 < n := by omega
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hδpos : 0 < δ := logarithmicTailTolerance_pos hn1 D
  have hδlower : 1 / (n : ℝ) ≤ δ := by
    have hpower : (Real.log (n : ℝ)) ^ D ≤ (n : ℝ) :=
      (le_abs_self _).trans hlogPower
    have hinv := one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos hlogpos D) hpower
    simpa only [δ, logarithmicTailTolerance,
      Real.rpow_neg (le_of_lt hlogpos), one_div] using hinv
  have hδupper : δ ≤ 4 * (r : ℝ) := by
    have htailOne : δ ≤ 1 := by
      dsimp only [δ, logarithmicTailTolerance]
      calc
        (Real.log (n : ℝ)) ^ (-D) ≤
            (Real.log (n : ℝ)) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
        _ = 1 := by simp
    have hrreal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
    linarith
  exact calibratedInitialHiddenDiskEnvelope_le_log_width n r hn hrank
    hrankUpper hδpos hδlower hδupper hlog

end

end MMNNTrain
