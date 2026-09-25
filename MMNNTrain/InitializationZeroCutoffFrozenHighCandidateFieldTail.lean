import MMNNTrain.InitializationZeroCutoffStrictComplementCanonicalTail
import MMNNTrain.InitializationPostKickStrictReferenceHilbertGoodEvent

/-!
# Tail for the literal frozen-high candidate discrepancy

The Hilbert good-event shell installs the strict-reference condition internally.
The statement is about the actual field and the concrete frozen-high candidate;
it contains no reference-condition parameter or shell hypothesis.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The actual strict-complementary output field and the literal frozen-high
candidate differ by at most the canonical radius, outside three inverse-log
failure charges. -/
theorem eventually_measureReal_zeroCutoffFrozenHighCandidateFieldError_le_threeLogTail
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ lambda
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | 22 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
          ‖initializationPostFirstKickOutputFeatureEuclideanSynthesis
              target (etaKick n r expansion) z
              ((sourceActualCompressionStrictHighComplementMatrix (M := M)
                (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
            initializationPostFirstKickStrictReferenceCandidateFeatureMap
              target (etaKick n r expansion)
              (nonAmplitudeEnvironmentTuple n r z)
              ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
                (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
              ((sourceActualCompressionStrictHighComplementMatrix (M := M)
                (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
        3 * logarithmicTailTolerance n D := by
  have htail := eventually_measureReal_zeroCutoffStrictComplementFieldError_le_threeLogTail
    target hR hD lambda
  filter_upwards [htail, eventually_ge_atTop 2] with n htail hn
  dsimp only at htail ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  let fullRadius := (n : ℝ) ^ 3
  let complementRadius := 1 / (n : ℝ) ^ 10
  let condition := initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv
    (n := n) (r := r) (M := M)
    target (by omega : n ≠ 0) tau expansion 1 (by norm_num)
      B B W B (Real.sqrt_nonneg _) fullRadius complementRadius
  have hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap
        target (etaKick n r expansion) := by
    rfl
  have h := htail 1 (by norm_num)
    (initializationPostKickStrictReferenceHilbertGoodEvent n r M B B W B tau
      fullRadius complementRadius)
    (1 : ℝ)⁻¹
    (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum +
          2 * (fullRadius + complementRadius) + complementRadius)))))
    condition hreference
  simpa only [initializationPostFirstKickStrictComplementFieldError_eq_candidate
    condition hreference] using h

#print axioms eventually_measureReal_zeroCutoffFrozenHighCandidateFieldError_le_threeLogTail

end

end MMNNTrain
