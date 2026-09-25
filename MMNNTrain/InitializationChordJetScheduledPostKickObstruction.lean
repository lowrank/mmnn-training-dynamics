import MMNNTrain.InitializationFrozenHiddenTaylorChordJetScheduledExactScoreSmallTailReal
import MMNNTrain.InitializationPostKickScoreRadiusObstruction

/-!
# The scheduled chart-jet score radius does not fit the coarse post-kick budget

The unconditional chart-jet score tail has a concrete small radius. For the
shared Gaussian trainable cap, that radius eventually lies below one, so the
previously proved scalar obstruction applies to the coarse first-kick
correction and post-kick chord-margin hypotheses. The score tail itself is
unaffected; a separate correction estimate is required downstream.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- The chart-jet radius is at most one whenever its normalized energy
parameter is between zero and one. -/
theorem chordJetScheduledScoreRadius_le_one {u : ℝ}
    (hu : 0 ≤ u) (huOne : u ≤ 1) :
    Real.sqrt ((u ^ 2 / 6) / 100) / 16 ≤ 1 := by
  have huSq : u ^ 2 ≤ 1 := by nlinarith
  have harg : (u ^ 2 / 6) / 100 ≤ (1 : ℝ) := by nlinarith
  have hroot : Real.sqrt ((u ^ 2 / 6) / 100) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt harg
  linarith

/-- The chart-jet inverse-log score radius cannot make the coarse equal-cap
post-kick chord margin compatible with its first-kick correction budget. -/
theorem eventually_not_postKick_coarseMargin_and_correction_at_chordJetRadius
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (expansion : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
      let scoreRadius := Real.sqrt ((u ^ 2 / 6) / 100) / 16
      ¬ (0 ≤ Real.sqrt (r : ℝ) * |expansion n| * Real.sqrt (scoreRadius ^ 2) -
            Real.sqrt ((r : ℝ) * ((n : ℝ) * B) ^ 2) ∧
          |etaKick n r (expansion n)| * ((n : ℝ) + 1) *
            (B + (n : ℝ) * B + target.coefficientSum) ≤ 1 / 8) := by
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_ge_atTop 1)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) (by norm_num : (0 : ℝ) < 1)
  have hqTwoOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 2 by linarith) (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hrank, hqOne, hqTwoOne]
    with n hn hr hqOne hqTwoOne
  dsimp only
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let residualCap := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
  let scoreRadius := Real.sqrt ((u ^ 2 / 6) / 100) / 16
  have hresidual : 0 ≤ residualCap := by
    dsimp [residualCap]
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have huNonneg : 0 ≤ u := by
    dsimp [u]
    have hqPos := logarithmicTailTolerance_pos hn (D + 2)
    positivity
  have huOne : u ≤ 1 := by
    dsimp [u]
    have hden : 0 < 8 * (1 + residualCap) := by positivity
    apply (div_le_iff₀ hden).2
    have hq : logarithmicTailTolerance n (D + 2) ≤ 1 := hqTwoOne.le
    nlinarith
  have hscoreNonneg : 0 ≤ scoreRadius := by
    dsimp [scoreRadius]
    positivity
  have hscoreOne : scoreRadius ≤ 1 :=
    chordJetScheduledScoreRadius_le_one huNonneg huOne
  exact not_postKickScoreMargin_and_firstKickCorrection_sharedQuantile target
    hn.le (by omega)
      (logarithmicTailTolerance_pos hn (D + 5)) hqOne.le
      hscoreNonneg hscoreOne

#print axioms chordJetScheduledScoreRadius_le_one
#print axioms eventually_not_postKick_coarseMargin_and_correction_at_chordJetRadius

end

end MMNNTrain
