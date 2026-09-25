import MMNNTrain.InitializationStrictLocalizedCovarianceScheduledLedger
import MMNNTrain.InitializationChordJetDiskScoreRadiusAlignment

/-!
# Unconditional scheduled strict localized covariance tail

The earlier scheduled ledger paid every event except the literal exact-score
small event. Shifting its shared Gaussian budget by three inverse-log powers
matches the unconditional chart-jet score tail and closes that probability
ledger without an additional assumption.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

/-- The complete disk-localized strict covariance event has a ten-tolerance
failure bound at the manuscript logarithmic rank and analytic-net schedule. -/
theorem eventually_measure_strictLocalizedCovarianceScheduledGoodEvent_compl_le_tenLogTail
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ))
        (strictLocalizedCovarianceScheduledGoodEvent
          target K M N₀ Dnet R (D + 3) (D + 4) 1 1 n)ᶜ ≤
      ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  have hledger := eventually_measure_strictLocalizedCovarianceScheduledGoodEvent_compl_le_score_add_tail
    target K M N₀ Dnet (by linarith : 0 < R) (by linarith : 0 ≤ D + 3)
      (D + 4) 1 1
  obtain ⟨_, _, _, _, htail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
      hR hD target
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hledger, htail, hlog.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with n hledger htail hlog hn
  dsimp only at htail
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n D
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hscore : strictLocalizedCovarianceScheduledExactScoreCharge
      target R (D + 3) (D + 4) n ≤ ENNReal.ofReal (9 * q) := by
    change μ (fullEntryEvent n r
      (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 3 + 2)))
      (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 3 + 2)))
      (fullEntryGaussianOuterThreshold n r (logarithmicTailTolerance n (D + 3 + 2)))
      (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n (D + 3 + 2))) ∩
        compactifiedExactScoreEndpointSmallEvent target
          (logarithmicTailTolerance n (D + 4))) ≤ ENNReal.ofReal (9 * q)
    exact (measure_mono inter_subset_right).trans htail
  have hq : logarithmicTailTolerance n (D + 4) ≤ q :=
    logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
  have hqNonneg : 0 ≤ q := (logarithmicTailTolerance_pos hn D).le
  calc
    μ (strictLocalizedCovarianceScheduledGoodEvent
        target K M N₀ Dnet R (D + 3) (D + 4) 1 1 n)ᶜ ≤
      strictLocalizedCovarianceScheduledExactScoreCharge target R (D + 3) (D + 4) n +
        ENNReal.ofReal (logarithmicTailTolerance n (D + 3 + 1)) := hledger
    _ ≤ ENNReal.ofReal (9 * q) + ENNReal.ofReal q := by
      exact add_le_add hscore (ENNReal.ofReal_le_ofReal (by
        simpa only [show D + 3 + 1 = D + 4 by ring] using hq))
    _ = ENNReal.ofReal (10 * q) := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 9 * q) hqNonneg]
      congr 1
      ring

#print axioms eventually_measure_strictLocalizedCovarianceScheduledGoodEvent_compl_le_tenLogTail

end

end MMNNTrain
