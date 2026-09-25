import MMNNTrain.InitializationPostKickSafeRidgeProjectedRowLogarithmicRankLedger
import MMNNTrain.InitializationFrozenHiddenTaylorChordJetScheduledExactScoreSmallTailReal
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
# A shared high-probability safe-ridge and non-small-score event

The calibrated analytic-net safe-ridge event and the chart-wide exact-score
anti-concentration event can be charged on the same initialization sample.
This is a union-bound splice, with no independence claim or new analytic
hypothesis.  It does not by itself supply the stopped-ball PL or entry
reconstruction inequalities of the main theorem.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- At logarithmic hidden rank, the actual safe-ridge/projected-row event
and the complement of the exact-score small event hold together with
failure at most twelve inverse-logarithmic tolerances. -/
theorem eventually_measureReal_postKickSafeRidge_and_exactScoreNonSmall_lower
    (K M N₀ Dnet : ℕ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (target : RealTrigPolynomial) (curveRadius meshStep : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
      let energyFloor := u ^ 2 / 6
      1 - 12 * δ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickSafeRidgeProjectedRowGoodEvent n r
            (analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
            (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
            (n - 1)
            (fullEntryGaussianTrainableThreshold n r δ)
            (fullEntryGaussianTrainableThreshold n r δ)
            (fullEntryGaussianOuterThreshold n r δ)
            (fullEntryGaussianTrainableThreshold n r δ)
            (curveRadius n) (meshStep n) 1 ∩
          (compactifiedExactScoreEndpointSmallEvent target
            (Real.sqrt (energyFloor / 100) / 16))ᶜ) := by
  have hsafe :=
    eventually_measureReal_initializationPostKickSafeRidgeProjectedRowGoodEvent_lower
      K M N₀ Dnet (by linarith : 0 < R) hD curveRadius meshStep
  obtain ⟨_, _, _, _, hscore⟩ :=
    exists_eventually_measureReal_compactifiedExactScoreEndpointSmallEvent_le_chordJetNineLogTail
      hR hD.le target
  filter_upwards [hsafe, hscore] with n hsafe hscore
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let residualCap := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
  let energyFloor := u ^ 2 / 6
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationPostKickSafeRidgeProjectedRowGoodEvent n r
    (analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
    (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
    (n - 1)
    (fullEntryGaussianTrainableThreshold n r δ)
    (fullEntryGaussianTrainableThreshold n r δ)
    (fullEntryGaussianOuterThreshold n r δ)
    (fullEntryGaussianTrainableThreshold n r δ)
    (curveRadius n) (meshStep n) 1
  let bad : Set (InitializationCoordinate n r → ℝ) :=
    compactifiedExactScoreEndpointSmallEvent target
    (Real.sqrt (energyFloor / 100) / 16)
  change 1 - 3 * δ ≤ μ.real good at hsafe
  change μ.real bad ≤ 9 * δ at hscore
  have hinter := measureReal_inter_compl_lower_of_measure_le
    μ good bad hsafe hscore
  change 1 - 12 * δ ≤ μ.real (good ∩ badᶜ)
  linarith

#print axioms eventually_measureReal_postKickSafeRidge_and_exactScoreNonSmall_lower

end

end MMNNTrain
