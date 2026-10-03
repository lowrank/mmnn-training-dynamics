import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetCoreGoodEvent
import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetDiskScoreRadiusAlignment

/-!
# Chord-jet score input for the analytic-net core

The scheduled exact-score tail can be inserted directly into the core-event
probability ledger.  Its inverse-log radius is chosen to be
`logarithmicTailTolerance n (D + 4)`, using the existing disk-radius
alignment theorem.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Real-valued form of the scheduled chord-jet score tail at the
`D + 4` inverse-log radius.  The radius match is supplied by the existing
disk-radius alignment lemma. -/
theorem eventually_measureReal_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (compactifiedExactScoreEndpointSmallEvent target
            (logarithmicTailTolerance n (D + 4))) ≤
        9 * logarithmicTailTolerance n D := by
  obtain ⟨_, _, _, _, htail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
      hR hD target
  filter_upwards [eventually_gt_atTop 1, htail] with n hn htail
  dsimp only at htail ⊢
  have hcharge : 0 ≤ 9 * logarithmicTailTolerance n D :=
    mul_nonneg (by norm_num) (logarithmicTailTolerance_pos (by omega) D).le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
  simpa only [Measure.real, ENNReal.toReal_ofReal hcharge] using hreal

/-- The core good-event lower bound with its score failure supplied by the
scheduled chord-jet exact-score tail.  The event radius is exactly the
`D + 4` inverse-log radius used by the radius-alignment theorem. -/
theorem eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_chordJetScore
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent D : ℝ} (hrankExponent : 2 ≤ rankExponent) (hD : 0 < D)
    (B A W H step sourceRadius : ℝ) (curveRadius : ℕ → ℝ)
    (shellSigma shellExponent : ℝ) (shellFailure : ℕ → ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius)
    (hshell : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankExponent n
      let q := logarithmicTailTolerance n shellExponent
      let residualFloor := initializationResidualFloorSharedQuantile
        shellSigma q
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent
          target B A W H residualFloor)ᶜ ≤ shellFailure n) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankExponent n
      let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
      let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
      let N := n - 1
      let scoreRadius := logarithmicTailTolerance n (D + 4)
      let q := logarithmicTailTolerance n shellExponent
      let residualFloor := initializationResidualFloorSharedQuantile
        shellSigma q
      1 - (fullEntryGaussianFailureBudget n r B A W H +
          postKickAnalyticCurveNetFailureBudget n r d L N 1 +
          9 * logarithmicTailTolerance n D + shellFailure n +
          (1 / 3 : ℝ) / sourceRadius ^ 2) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (target.initializationPostKickAnalyticCurveNetCoreGoodEvent
            n r d L N B A W H (curveRadius n) step 1 scoreRadius
              residualFloor sourceRadius) := by
  have hscore := eventually_measureReal_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
    hrankExponent hD.le target
  have hrankPos : ∀ᶠ n : ℕ in atTop,
      0 < logarithmicHiddenRank rankExponent n :=
    (tendsto_logarithmicHiddenRank_atTop (lt_of_lt_of_le (by norm_num) hrankExponent)).eventually
      (eventually_gt_atTop 0)
  filter_upwards [eventually_gt_atTop 1, hrankPos, hscore, hshell] with
      n hn hrankPos hscore hshell
  dsimp only at hscore hshell ⊢
  let r := logarithmicHiddenRank rankExponent n
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let N := n - 1
  let scoreRadius := logarithmicTailTolerance n (D + 4)
  let q := logarithmicTailTolerance n shellExponent
  let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
  have hscoreReal :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
        9 * logarithmicTailTolerance n D := by
    simpa only [r, scoreRadius] using hscore
  have hrankPos' : 0 < r := by simpa only [r] using hrankPos
  have hN : 0 < N := by dsimp [N]; omega
  have hshellReal :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationFullEntryResidualL2LowerShellEvent
            target B A W H residualFloor)ᶜ ≤ shellFailure n := by
    simpa only [r, q, residualFloor] using hshell
  exact target.measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower
    (Nat.ne_of_gt (by omega)) (Nat.ne_of_gt hrankPos') hN hB hA hW hH.le
      (by norm_num) hsourceRadius hscoreReal hshellReal

end RealTrigPolynomial

end

end MMNNTrain
