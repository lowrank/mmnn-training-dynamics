import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictLocalizedCovariance

/-!
# Scheduled strict-projection lower chord from the initial disk shell

The scalar projection-error margin is already available for the manuscript
exponents. This module applies it to the literal strict-projection chord
event, leaving only the separately calibrated event probabilities.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The actual shared-Gaussian threshold, sharp zero-cutoff source radii,
and disk envelope give the canonical projected lower chord on every sample
in the existing joint event. -/
theorem eventually_initialHiddenDisk_strictProjectedCanonicalChordLower_sharedGaussian
    (target : RealTrigPolynomial) {R : ℝ} (hR : 0 < R)
    (Dtail diskD zeta D delta : ℝ) (hDtail : 0 ≤ Dtail)
    (hdiskD : 0 ≤ diskD) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δtail := logarithmicTailTolerance n Dtail
      let δdisk := logarithmicTailTolerance n diskD
      let B := fullEntryGaussianTrainableThreshold n r δtail
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)
      let u := logarithmicTailTolerance n zeta
      let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
      let complementRadius := 1 / (n : ℝ) ^ 10
      let nodeBound := complexDiskLatticeNodeThreshold r 2 n (δdisk / 2)
      let energyBound := complexDiskLatticeEnergyThreshold n r (δdisk / 2)
      let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk
      ∀ (M : ℕ) (A W H tau : ℝ) (z : InitializationCoordinate n r → ℝ),
        z ∈ initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent
          n r M n target B A W H tau highRadius complementRadius u 2
            nodeBound energyBound biasBound →
        initializationPostFirstKickStrictFrozenHighSample
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∈
          initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
            n r target expansion
              (postKickPopulationGaussianCanonicalLowerChordThreshold r) := by
  have hmargins := eventually_initialHiddenDisk_strictProjectedChordMarginPremises_sharedGaussian
    target hR Dtail diskD zeta D delta hDtail hdiskD hD hdelta
  filter_upwards [hmargins, eventually_ge_atTop 2] with n hmargins hn
  dsimp only at hmargins ⊢
  intro M A W H tau z hz
  have hn0 : n ≠ 0 := by omega
  have hB : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n Dtail) := by
    unfold fullEntryGaussianTrainableThreshold
    positivity
  have hhigh : 0 ≤ (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10 := by positivity
  have hcomp : 0 ≤ 1 / (n : ℝ) ^ 10 := by positivity
  have hnode : 0 ≤ complexDiskLatticeNodeThreshold
      (logarithmicHiddenRank R n) 2 n (logarithmicTailTolerance n diskD / 2) := by
    unfold complexDiskLatticeNodeThreshold
    exact Real.sqrt_nonneg _
  have hbias : 0 ≤ initializationComplexDiskLatticeFullHiddenBiasThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n diskD) := by
    unfold initializationComplexDiskLatticeFullHiddenBiasThreshold
    exact Real.sqrt_nonneg _
  have hu : 0 ≤ logarithmicTailTolerance n zeta :=
    (logarithmicTailTolerance_pos (by omega : 1 < n) zeta).le
  have hlower : 0 ≤ postKickPopulationGaussianCanonicalLowerChordThreshold
      (logarithmicHiddenRank R n) := by
    unfold postKickPopulationGaussianCanonicalLowerChordThreshold
    positivity
  exact initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent_implies_lower
    target hn0 ((Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta))
      hB hhigh hcomp (by norm_num : (0 : ℝ) < 2) (by omega : 0 < n)
      (by norm_num : (2 : ℝ) ≤ 2) hnode hbias hu hlower hmargins.1 hmargins.2 hz

end

end MMNNTrain
