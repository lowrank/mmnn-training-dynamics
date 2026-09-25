import MMNNTrain.InitializationFrozenHiddenTaylorChordJetScheduledExactScoreSmallTail
import MMNNTrain.InitializationInitialHiddenDiskStrictProjectionScheduleBridge

/-!
# Aligning the chart-jet score tail with the initial-disk chord schedule

One additional inverse-logarithmic power absorbs the fixed constants in the
chart-jet radius. The resulting smaller score event can be used in the
disk-localized post-kick chord argument without a new Gaussian estimate.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- The disk schedule's score radius is eventually below the radius of the
unconditional chart-jet exact-score tail. -/
theorem eventually_chordJetDiskScoreRadius_le_scheduledExactScoreRadius
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let cap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + cap))
      logarithmicTailTolerance n (D + 4) ≤ Real.sqrt ((u ^ 2 / 6) / 100) / 16 := by
  let C : ℝ := 7 + target.coefficientSum + D
  have hC : 0 < C := by
    dsimp [C]
    have ht := target.coefficientSum_nonneg
    linarith
  have hfloor := eventually_compactifiedChordActualScore_energyFloorParameter_lower
    (R := R) hD target
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (3200 * C) (D + 3) (by positivity)
  filter_upwards [hfloor, hscale, eventually_gt_atTop 1] with n hfloor hscale hn
  dsimp only at hfloor ⊢
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let cap := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + cap))
  change logarithmicTailTolerance n (D + 3) / (8 * C) ≤ u at hfloor
  have hu : 0 ≤ u := by
    have hcap : 0 ≤ cap := by
      dsimp [cap]
      exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
        (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
    dsimp [u]
    exact div_nonneg (logarithmicTailTolerance_pos hn (D + 2)).le (by positivity)
  have hq : logarithmicTailTolerance n (D + 4) ≤
      logarithmicTailTolerance n (D + 3) / (3200 * C) := by
    apply (le_div_iff₀ (by positivity : 0 < 3200 * C)).2
    simpa only [show D + 3 + 1 = D + 4 by ring, mul_comm] using hscale.le
  have hbase : logarithmicTailTolerance n (D + 3) / (3200 * C) ≤ u / 400 := by
    have hh := div_le_div_of_nonneg_right hfloor (by norm_num : (0 : ℝ) ≤ 400)
    calc
      logarithmicTailTolerance n (D + 3) / (3200 * C) =
          (logarithmicTailTolerance n (D + 3) / (8 * C)) / 400 := by
            field_simp [ne_of_gt hC]
            ring
      _ ≤ u / 400 := hh
  have hroot : u / 25 ≤ Real.sqrt ((u ^ 2 / 6) / 100) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg u]
  calc
    logarithmicTailTolerance n (D + 4) ≤
        logarithmicTailTolerance n (D + 3) / (3200 * C) := hq
    _ ≤ u / 400 := hbase
    _ = (u / 25) / 16 := by ring
    _ ≤ Real.sqrt ((u ^ 2 / 6) / 100) / 16 := by gcongr

/-- The smaller disk-schedule score event inherits the nine-tolerance
unconditional chart-jet tail. -/
theorem exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N₀ : ℕ, ∃ deltaEnv : ℝ, 0 < N₀ ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreEndpointSmallEvent target
            (logarithmicTailTolerance n (D + 4))) ≤
          ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
  obtain ⟨N₀, deltaEnv, hN₀, hdeltaEnv, htail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_chordJetNineLogTail
      hR hD target
  have hradius := eventually_chordJetDiskScoreRadius_le_scheduledExactScoreRadius
    (R := R) hD target
  refine ⟨N₀, deltaEnv, hN₀, hdeltaEnv, ?_⟩
  filter_upwards [htail, hradius] with n htail hradius
  dsimp only at htail hradius ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let cap := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + cap))
  have hinclusion : compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target
      (logarithmicTailTolerance n (D + 4)) ⊆
      compactifiedExactScoreEndpointSmallEvent target (Real.sqrt ((u ^ 2 / 6) / 100) / 16) := by
    intro z hz
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, hk.trans hradius⟩
  exact (measure_mono hinclusion).trans htail

#print axioms eventually_chordJetDiskScoreRadius_le_scheduledExactScoreRadius
#print axioms exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail

end

end MMNNTrain
