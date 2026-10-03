import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedActualScoreSharedEnergyLogAmplitudeTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSharedTotalAmplitudeEnergyEvent
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetScheduledSharedTotalAmplitudeTail

/-!
# Scheduled global charge for the augmented shared chord event

The physical output-amplitude energy cap is intersected only once with the
existing quarter-rank shared band. The original failure ledger is preserved,
and the extra charge is `exp (-n/4)` rather than a grid-sized union.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

theorem exists_eventually_frozenChordJet_sharedTotalAmplitude_tail_quarterRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ deltaEnv : ℝ, 0 < N ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let qEntry := logarithmicTailTolerance n (D + 5)
        let B := fullEntryGaussianTrainableThreshold n r qEntry
        let W := fullEntryGaussianOuterThreshold n r qEntry
        let residualCap := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
        ∃ M : ℕ, M = r / 4 ∧ 2 * (M + 3) < r ∧
          (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
            (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent n r M target
              (u ^ 2 / 6) (Real.log (n : ℝ)) residualCap B B W B
              (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8)))ᶜ ≤
            ENNReal.ofReal (logarithmicTailTolerance n D) +
              ENNReal.ofReal (∑ _k : Fin n,
                2 * Real.exp (-(Real.log (n : ℝ)) ^ 2 / (2 * (1 / 3 : ℝ)))) +
              (ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) +
                ENNReal.ofReal (logarithmicTailTolerance n (D + 3))) +
              ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B + qEntry / 8) +
              ENNReal.ofReal (Real.exp (-(n : ℝ) / 4)) := by
  obtain ⟨N, deltaEnv, hN, hdeltaEnv, hshared⟩ :=
    exists_eventually_sharedActualScoreEnergyBand_logAmplitude_tail_quarterRank
      hR hD target
  refine ⟨N, deltaEnv, hN, hdeltaEnv, ?_⟩
  filter_upwards [hshared, eventually_gt_atTop (0 : ℕ)] with n hshared hn
  dsimp only at hshared ⊢
  obtain ⟨M, hM, hwidth, hmeasure⟩ := hshared
  refine ⟨M, hM, hwidth, ?_⟩
  let r := logarithmicHiddenRank R n
  let qEntry := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r qEntry
  let W := fullEntryGaussianOuterThreshold n r qEntry
  let residualCap := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
  have hnew := measure_initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent_compl_le
    n r M (Nat.ne_of_gt hn) target (u ^ 2 / 6) (Real.log (n : ℝ))
    residualCap B B W B (factorialCauchyAllOrderCalibrationAmplitude r (qEntry / 8))
  exact hnew.trans (add_le_add hmeasure le_rfl)

#print axioms exists_eventually_frozenChordJet_sharedTotalAmplitude_tail_quarterRank

end

end MMNNTrain
