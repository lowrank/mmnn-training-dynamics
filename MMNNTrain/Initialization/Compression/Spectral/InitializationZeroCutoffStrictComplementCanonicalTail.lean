import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffStrictComplementThreeWayUnion
import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffThreeWayRadius

/-!
# Canonical three-way strict-complement tail at cutoff zero

The conditional Gaussian null tail, unconditional small-field tail, and
unconditional actual-map tail combine through the exact zero-cutoff split.
The strict-reference condition remains an explicit hypothesis.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- Conditional on the literal strict-reference condition, the entire
strict-complement field exceeds `22 n⁻¹ᐟ⁴⁰⁰` with probability at most three
copies of the requested inverse-log tolerance. -/
theorem eventually_measureReal_zeroCutoffStrictComplementFieldError_le_threeLogTail
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ lambda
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
            {z | 22 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
              ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ≤
            3 * logarithmicTailTolerance n D := by
  have hsmall := eventually_measureReal_zeroCutoffAdaptiveSmallTailEvent_le_logTail
    target hR hD lambda
  have hnull := eventually_measureReal_zeroCutoffAdaptiveNullTailEvent_le_logTail
    target hR hD lambda
  have hmap := eventually_measureReal_zeroCutoffActualMapTailEvent_le_logTail
    target hR hD lambda
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hsmall, hnull, hmap, hlog, eventually_ge_atTop 2] with
    n hsmall hnull hmap hlog hn
  dsimp only at hsmall hnull hmap ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let smallRadius := 20 * (n : ℝ) ^ (-(1 : ℝ) / 400)
  let nullRadius := (n : ℝ) ^ (-(1 : ℝ) / 100)
  let actualRadius := 1 / (n : ℝ) ^ 9
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  intro mu hmu shell dimensionBound covarianceError condition hreference
  have hnull' := hnull mu hmu shell dimensionBound covarianceError condition hreference
  have hraw := measureReal_initializationStrictComplementFieldError_tail_le_zeroCutoff_threeWay
    target expansion tau condition hreference smallRadius nullRadius actualRadius
  have hradius : smallRadius + nullRadius + actualRadius ≤
      22 * (n : ℝ) ^ (-(1 : ℝ) / 400) :=
    zeroCutoff_threeWayRadius_le_twentyTwo n (by omega)
  have hsubset :
      {z | 22 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
        ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ⊆
      {z | smallRadius + nullRadius + actualRadius <
        ‖initializationPostFirstKickStrictComplementFieldError condition z‖} := by
    intro z hz
    exact lt_of_le_of_lt hradius hz
  have hmap' : logarithmicTailTolerance n (D + 4) ≤
      logarithmicTailTolerance n D := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  calc
    μ.real {z | 22 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
        ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ≤
      μ.real {z | smallRadius + nullRadius + actualRadius <
        ‖initializationPostFirstKickStrictComplementFieldError condition z‖} :=
      measureReal_mono hsubset
    _ ≤ μ.real (initializationAdaptiveCutoffBandSmallTailEvent
          n r M target expansion tau 0 smallRadius) +
        μ.real (initializationAdaptiveCutoffBandNullTailEvent
          n r M target expansion tau 0 nullRadius) +
        μ.real (initializationZeroCutoffActualMapTailEvent
          n r M target expansion tau actualRadius) := hraw
    _ ≤ 3 * logarithmicTailTolerance n D := by
      dsimp only [μ, r, q, delta, M, tau, expansion, smallRadius,
        nullRadius, actualRadius] at hsmall hnull' hmap ⊢
      linarith

#print axioms eventually_measureReal_zeroCutoffStrictComplementFieldError_le_threeLogTail

end

end MMNNTrain
