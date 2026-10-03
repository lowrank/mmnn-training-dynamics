import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCanonicalNullFieldProbability
import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffNullMapErrorBound

/-!
# Canonical conditional Gaussian null-field tail at cutoff zero

The existing cutoff-band Gaussian ledger is uniform in the lower cutoff.
Specializing it at zero keeps the compression-null sector compatible with the
deterministic actual-map error bound.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The literal zero-cutoff null-field tail meets the inverse-log budget on
the canonical rank, degree, and positive upper-cutoff schedule. -/
theorem eventually_measureReal_zeroCutoffAdaptiveNullTailEvent_le_logTail
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let radius := (n : ℝ) ^ (-(1 : ℝ) / 100)
      ∀ (mu : ℝ) (hmu : 0 < mu)
        (shell : Set (InitializationCoordinate n r → ℝ))
        (dimensionBound covarianceError : ℝ)
        (condition : InitializationPostFirstKickStrictReferenceCondition
          target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError),
        condition.referenceFeatureMap =
            initializationPostFirstKickStrictReferenceCandidateFeatureMap
              target (etaKick n r expansion) →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
            (initializationAdaptiveCutoffBandNullTailEvent
              n r M target expansion tau 0 radius) ≤
            logarithmicTailTolerance n D := by
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  have hqSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  have hmarkov :=
    eventually_positiveFineAdaptiveCutoffBandMarkovCharge_le_quarterLogTail
      target hR hD lambda
  have habsorb := eventually_adaptiveCutoffBandNullField_canonicalCharge_le_logTail D
  filter_upwards [eventually_gt_atTop 1, hrank, hqSmall, hmarkov, habsorb] with
    n hn hrank hqSmall hmarkov habsorb
  dsimp only
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let radius := (n : ℝ) ^ (-(1 : ℝ) / 100)
  intro mu hmu shell dimensionBound covarianceError condition hreference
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
  have hradius : 0 < radius := by
    dsimp only [radius]
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hraw :=
    measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_le_smallBudget
      expansion condition hreference N hN hM hn0 hr0 0 (le_refl 0) htau
      (by change (0 : ℝ) ^ 2 ≤ tau ^ 2; nlinarith [sq_nonneg tau])
      htau hq hqBudget hdelta hdeltaOne hradius
  have hmarkov' : (1 / 3 : ℝ) *
      (positiveFineAdaptiveCutoffBandHilbertSchmidtRadius target R D lambda n) ^ 2 /
      radius ^ 2 ≤ q / 4 := by
    simpa only [radius, q] using hmarkov
  dsimp only at hraw
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationAdaptiveCutoffBandNullTailEvent
        n r M target expansion tau 0 radius) ≤
      2 * q + (9 / 2 : ℝ) * delta +
        (1 / 3 : ℝ) *
          (positiveFineAdaptiveCutoffBandHilbertSchmidtRadius target R D lambda n) ^ 2 /
            radius ^ 2 at hraw
  have hcharge : (27 / 8 : ℝ) * q ≤ logarithmicTailTolerance n D := by
    simpa only [q] using habsorb
  dsimp only [r, q, delta, M, tau, expansion, radius] at hraw ⊢
  linarith

#print axioms eventually_measureReal_zeroCutoffAdaptiveNullTailEvent_le_logTail

end

end MMNNTrain
