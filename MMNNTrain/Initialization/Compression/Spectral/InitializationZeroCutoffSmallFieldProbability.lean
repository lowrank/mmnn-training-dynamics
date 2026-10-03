import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCanonicalSmallFieldProbability
import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffNullFieldProbability

/-!
# Canonical cutoff-band small-field tail at cutoff zero

The finite-rank lower-amplitude radius and the cutoff-band source estimate
remain valid at lower cutoff zero. This gives the small-field component of the
same split whose null-field and actual-map components use the zero cutoff.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The literal zero-cutoff small-field event has the calibrated inverse-log
tail, with the same power-small radius as the positive-cutoff version. -/
theorem eventually_measureReal_zeroCutoffAdaptiveSmallTailEvent_le_logTail
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let radius := 20 * (n : ℝ) ^ (-(1 : ℝ) / 400)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationAdaptiveCutoffBandSmallTailEvent
          n r M target expansion tau 0 radius) ≤
        logarithmicTailTolerance n D := by
  have hprod := eventually_positiveFineLowerCutoffRadius_mul_cutoffBandHS_le
    target hR hD lambda
  have habsorb := eventually_adaptiveCutoffBandNullField_canonicalCharge_le_logTail D
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  have hqSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  filter_upwards [hprod, habsorb, hrank, hqSmall, eventually_gt_atTop 1] with
    n hprod habsorb hrank hqSmall hn
  dsimp only at hprod ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let radius := 20 * (n : ℝ) ^ (-(1 : ℝ) / 400)
  let B := fullEntryGaussianTrainableThreshold n r q
  let Wfull := fullEntryGaussianOuterThreshold n r q
  let Wdisk := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r delta
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M Wfull delta
  let rowRadius := (r : ℝ) * Wdisk
  let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let nodeBound := complexDiskLatticeNodeThreshold r 7 N (delta / 2)
  let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta
  let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    nodeBound energyBound biasBound
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N Henv delta
  let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
  let Dbound := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
  let E := (initializationDirectTaylorH10CauchyRemainderEnvelope
    n r N energyBound meshError Wdisk M + tau) * lowerRadius
  let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
    (2 * E * (Dbound + 2 * highRadius + E)))
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by dsimp only [r] at *; omega
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hcount : 1 ≤ (fullEntryGaussianCoordinateCount n r : ℝ) := by
    exact_mod_cast (by
      unfold fullEntryGaussianCoordinateCount
      omega : 1 ≤ fullEntryGaussianCoordinateCount n r)
  have hqBudget : q ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ) := by linarith
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have hdeltaOne : delta ≤ 1 := by dsimp only [delta]; linarith
  have hN : 0 < N := by
    dsimp only [N, initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice]
    exact initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos
      n r _ _ 1
  have hM : 10 ≤ M := by
    dsimp only [M, generalDeltaStrictTailDegree,
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree,
      initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree]
    exact ten_le_invTwoPowElevenLogDegree _ _
  have htau : 0 ≤ tau := (renewalScalePositiveStrictCutoff_pos n r M hn0).le
  obtain ⟨hnode, henergy, hbias, houtput, houter⟩ :=
    complexDiskLattice_radiusSeven_unionBudgets_of_le_one n r N hn0 hr0 hN hdeltaOne
  have hraw :=
    measureReal_initializationPostFirstKickHighSmallSmallErrorField_le_gaussianCalibrated
      target hn0 hr0 expansion tau 0 htau
      (by nlinarith [sq_nonneg tau])
      N hN hM hq hqBudget hdelta hdeltaOne hnode henergy hbias houtput houter
  have hprod' : lowerRadius * rho ≤ radius := by
    change lowerRadius * rho ≤ radius at hprod
    exact hprod
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hsubset : initializationAdaptiveCutoffBandSmallTailEvent
      n r M target expansion tau 0 radius ⊆
      initializationAdaptiveCutoffBandSmallTailEvent
        n r M target expansion tau 0 (lowerRadius * rho) := by
    intro z hz
    exact lt_of_le_of_lt hprod' hz
  have htail : μ.real (initializationAdaptiveCutoffBandSmallTailEvent
      n r M target expansion tau 0 radius) ≤ 2 * q + (9 / 2 : ℝ) * delta := by
    calc
      μ.real (initializationAdaptiveCutoffBandSmallTailEvent
          n r M target expansion tau 0 radius) ≤
          μ.real (initializationAdaptiveCutoffBandSmallTailEvent
            n r M target expansion tau 0 (lowerRadius * rho)) :=
        measureReal_mono hsubset
      _ ≤ 2 * q + (9 / 2 : ℝ) * delta := by
        simpa only [μ, B, Wfull, Wdisk, highRadius, rowRadius, energyBound,
          nodeBound, biasBound, Henv, meshError, lowerRadius, Dbound, E, rho,
          initializationAdaptiveCutoffBandSmallTailEvent] using hraw
  have hcharge : (27 / 8 : ℝ) * q ≤ logarithmicTailTolerance n D := by
    simpa only [q] using habsorb
  dsimp only [r, q, delta, M, tau, expansion, radius] at htail ⊢
  linarith

#print axioms eventually_measureReal_zeroCutoffAdaptiveSmallTailEvent_le_logTail

end

end MMNNTrain
