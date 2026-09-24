import MMNNTrain.InitializationFrozenHiddenTaylorChordJetExactScoreSmallTail
import MMNNTrain.InitializationFrozenHiddenTaylorChordJetSharedTotalAmplitudeLogTail
import MMNNTrain.InitializationFrozenHiddenTaylorChordJetScheduledGaussianCharge
import MMNNTrain.InitializationFrozenHiddenTaylorChordJetScheduledSharedTotalAmplitudeUniformLogEvent
import MMNNTrain.InitializationFrozenHiddenTaylorChordJetScheduledMeshSlack
import MMNNTrain.InitializationFrozenHiddenTaylorChordActualScoreErrorSchedule

/-!
# Scheduled unconditional exact-score small-event tail

The logarithmic-rank chart and grid charges fit two inverse-logarithmic
tolerances; the augmented shared event costs seven.  The scheduled exact
score radius is a strict half of the verified positive score margin.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- At the tracked logarithmic rank and width-cutoff chord mesh, the exact
compactified score is small with probability at most nine inverse-logarithmic
tolerances. -/
theorem exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_chordJetNineLogTail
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
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreEndpointSmallEvent target
            (Real.sqrt (energyFloor / 100) / 16)) ≤
          ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
  obtain ⟨N₀, deltaEnv, hN₀, hdeltaEnv, hshared⟩ :=
    exists_eventually_frozenChordJet_sharedTotalAmplitude_logTail hR hD target
  have hgaussian := eventually_frozenChordJet_chart_add_gridGaussianCharge_lt hR hD
  have huniform := eventually_frozenChordJet_scheduledSharedTotalAmplitude_uniformLogEvent
    (by linarith : 0 < R) hD target
  have hmesh := eventually_scheduledChordJet_widthCutoffMesh_marginSlack hR hD target
  have herror := eventually_scaledFactorialChordActualScoreError_le_scheduledNodeMargin
    hR hD target
  have hcalibration := eventually_frozenChordJet_scheduledEnergyCalibration
    (R := R) hD target
  have hqSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) (by norm_num : (0 : ℝ) < 1)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨N₀, deltaEnv, hN₀, hdeltaEnv, ?_⟩
  filter_upwards [hshared, hgaussian, huniform, hmesh, herror, hcalibration,
    hqSmall, hlog.eventually (eventually_ge_atTop 1), eventually_gt_atTop 1]
      with n hshared hgaussian huniform hmesh herror hcalibration hqSmall hlog hn
  dsimp only at hshared hgaussian huniform hmesh herror hcalibration ⊢
  let r := logarithmicHiddenRank R n
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) 1
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let residualCap := B + target.coefficientSum +
    frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
  let energyFloor := u ^ 2 / 6
  let K := frozenChordJetScheduledEnergyConstant target D *
    Real.log (Real.log (n : ℝ)) + 1
  obtain ⟨M, hM, hwidth, hsharedCharge⟩ := hshared
  have hnPos : 0 < n := huniform.1.1
  have hrPos : 0 < r := huniform.1.2
  have hNPos : 0 < N :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n r (n : ℝ) 1
  have hqPos : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hqOne : q ≤ 1 := hqSmall.le
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hcenter : 1 ≤ ((n : ℝ) + 1) * B :=
    fullEntryGaussianTrainableThreshold_center (by omega : 1 ≤ n) hqPos hqOne
  have hL : 1 ≤ L := by
    apply one_le_factorialCauchyAllOrderCalibrationAmplitude (by omega : r ≠ 0)
      (by positivity : 0 < q / 8)
    have hrReal : (1 : ℝ) ≤ r := by exact_mod_cast hrPos
    linarith
  have hC : 0 ≤ frozenChordJetScheduledEnergyConstant target D :=
    frozenChordJetScheduledEnergyConstant_nonneg target hD
  have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog
  have hK : 0 < K := by dsimp [K]; positivity
  have hresidual : 0 ≤ residualCap := by
    dsimp [residualCap]
    exact add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have huPos : 0 < u := by
    dsimp [u]
    exact div_pos (logarithmicTailTolerance_pos hn (D + 2)) (by positivity)
  have hfloor : 0 < energyFloor := by dsimp [energyFloor]; positivity
  have hsPos : 0 < Real.sqrt (energyFloor / 100) :=
    Real.sqrt_pos.2 (div_pos hfloor (by norm_num))
  have hmesh' : Real.log (n : ℝ) * (4 / (N : ℝ)) ≤
      Real.sqrt (energyFloor / 100) - Real.sqrt (energyFloor / 100) / 4 := by
    have h := hmesh
    change Real.log (n : ℝ) * (4 / (N : ℝ)) ≤
      Real.sqrt (energyFloor / 100) / 2 -
        Real.sqrt (energyFloor / 100) / 4 at h
    linarith
  have herror' : Real.sqrt (r : ℝ) *
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M B L W B (B + target.coefficientSum) 1 ≤
      Real.sqrt (energyFloor / 100) / 8 := by
    subst M
    simpa only [r, B, W, L, residualCap, u, energyFloor, q] using herror
  have hscoreRadius : Real.sqrt (energyFloor / 100) / 16 <
      Real.sqrt (energyFloor / 100) / 4 - Real.sqrt (r : ℝ) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M B L W B (B + target.coefficientSum) 1 := by
    linarith
  have htail := measure_compactifiedExactScoreEndpointSmallEvent_le_chordJetRankTail
    (amplitudeCap := Real.log (n : ℝ))
    (margin := Real.sqrt (energyFloor / 100) / 4)
    (scoreRadius := Real.sqrt (energyFloor / 100) / 16)
    target hnPos hrPos hNPos hwidth hK hL hcenter hB hB hW hB hfloor
      hresidual hcalibration huniform.2.1 hmesh' hscoreRadius
  have htail' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target
          (Real.sqrt (energyFloor / 100) / 16)) ≤
      ENNReal.ofReal (7 * logarithmicTailTolerance n D) +
        (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
          ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) := by
    exact htail.trans (add_le_add hsharedCharge le_rfl)
  have hqNonneg : 0 ≤ logarithmicTailTolerance n D :=
    (logarithmicTailTolerance_pos hn D).le
  have hgaussian' : Real.exp (-(r : ℝ)) +
      (((N + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-(r : ℝ) / 32) <
      2 * logarithmicTailTolerance n D := by
    simpa only [r, N] using hgaussian
  have hgaussianCharge : ENNReal.ofReal (Real.exp (-(r : ℝ))) +
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) ≤
      ENNReal.ofReal (2 * logarithmicTailTolerance n D) := by
    rw [← ENNReal.ofReal_natCast ((N + 1) ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (((N + 1) ^ 2 : ℕ) : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hgaussian'.le
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target
          (Real.sqrt (energyFloor / 100) / 16)) ≤
        ENNReal.ofReal (7 * logarithmicTailTolerance n D) +
          (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
            ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) := htail'
    _ ≤ ENNReal.ofReal (7 * logarithmicTailTolerance n D) +
        ENNReal.ofReal (2 * logarithmicTailTolerance n D) :=
      add_le_add le_rfl hgaussianCharge
    _ = ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

#print axioms exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_chordJetNineLogTail

end

end MMNNTrain
