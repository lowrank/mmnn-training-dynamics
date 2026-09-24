import MMNNTrain.InitializationFrozenHiddenTaylorChordJetScheduledExactScoreSmallTail

/-!
# Real-valued scheduled exact-score small-event tail

This is the `Measure.real` interface for post-kick score adapters.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- The scheduled exact-score endpoint small event has the same nine-tolerance
bound when its probability is read as a real number. -/
theorem exists_eventually_measureReal_compactifiedExactScoreEndpointSmallEvent_le_chordJetNineLogTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N₀ : ℕ, ∃ deltaEnv : ℝ, 0 < N₀ ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let q := logarithmicTailTolerance n (D + 5)
        let B := fullEntryGaussianTrainableThreshold n r q
        let residualCap := B + target.coefficientSum +
          frozenResidualNormLogarithmicRadius n (D + 3)
        let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
        let energyFloor := u ^ 2 / 6
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (compactifiedExactScoreEndpointSmallEvent target
            (Real.sqrt (energyFloor / 100) / 16)) ≤
          9 * logarithmicTailTolerance n D := by
  obtain ⟨N₀, deltaEnv, hN₀, hdeltaEnv, htail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_chordJetNineLogTail
      hR hD target
  refine ⟨N₀, deltaEnv, hN₀, hdeltaEnv, ?_⟩
  filter_upwards [htail, eventually_gt_atTop 1] with n htail hn
  dsimp only at htail ⊢
  have hcharge : 0 ≤ 9 * logarithmicTailTolerance n D :=
    mul_nonneg (by norm_num) (logarithmicTailTolerance_pos hn D).le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
  simpa only [Measure.real, ENNReal.toReal_ofReal hcharge] using hreal

#print axioms exists_eventually_measureReal_compactifiedExactScoreEndpointSmallEvent_le_chordJetNineLogTail

end

end MMNNTrain
