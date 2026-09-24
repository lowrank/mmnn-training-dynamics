import MMNNTrain.InitializationCompactifiedActualScoreRestrictedNodeSmallBall
import MMNNTrain.InitializationFullEntryCompactifiedExactScoreFiniteNetTail

/-!
# Uniform literal-score reduction with one shared-event charge

The exact endpoint grid and the restricted fifth-power node bound are
composed here.  All remaining rate choices are scalar: the continuum radius,
mesh size, atlas variance, and the shared-event complement budget.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal Real

noncomputable section

/-- The continuum exact-score small event is bounded by one shared-event
failure and the fifth-power atlas charge times the two-dimensional grid size. -/
theorem measure_compactifiedExactScoreEndpointSmallEvent_le_sharedEnergyBand_atlas
    {n r M N : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    {delta energyFloor amplitudeCap residualCap sigma u : ℝ}
    (hn : 0 < n) (hr : r ≠ 0) (hN : 0 < N)
    (hdelta : 0 < delta) (hsmall : delta ≤ 20 * (r : ℝ))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * residualCap ^ 2))
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * residualCap ^ 2)) ^ 4)
    (ht : 0 ≤ u + Real.sqrt (r : ℝ) *
      ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N))
    (hthreshold : 0 ≤ u + Real.sqrt (r : ℝ) *
      ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N) +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    let L := factorialCauchyAllOrderCalibrationAmplitude r delta
    let shared := initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
      energyFloor amplitudeCap residualCap B A W H L
    let t := u + Real.sqrt (r : ℝ) *
      ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target u) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (shared ∩ fullEntryEvent n r B A W H)ᶜ +
        ((N + 1) ^ 2 : ℝ≥0∞) *
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
                n r M A L W H (B + target.coefficientSum) 1)))) ^ 5 := by
  let L := factorialCauchyAllOrderCalibrationAmplitude r delta
  let shared := initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
    energyFloor amplitudeCap residualCap B A W H L
  let t := u + Real.sqrt (r : ℝ) *
    ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N)
  let charge : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
        (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M A L W H (B + target.coefficientSum) 1)))) ^ 5
  have hnode : ∀ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (shared ∩ fullEntryEvent n r B A W H ∩
          compactifiedExactScoreGridNodeSmallEvent B A W target u p) ≤ charge := by
    intro p
    let endpoint := compactifiedChordEndpointGridPoint hN p
    have hfixed := measure_initialHiddenKickCompactifiedChordScore_inter_sharedEnergyBand_le
      B A W H M target endpoint (Nat.ne_of_gt hn) hr hdelta hsmall hcenter
      hB hA hW hH hrank henergyFloor hamplitudeCap hT hsigmaSq ht hthreshold hsigma
    have hsubset : shared ∩ fullEntryEvent n r B A W H ∩
        compactifiedExactScoreGridNodeSmallEvent B A W target u p ⊆
        {z | ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            endpoint.1.1 endpoint.1.2 i) ^ 2 ≤ t ^ 2} ∩ shared := by
      intro z hz
      refine ⟨?_, hz.1.1⟩
      have hnorm : ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            endpoint.1.1 endpoint.1.2‖ ≤ t := by
        simpa only [endpoint, compactifiedChordEndpointGridPoint,
          compactifiedExactScoreGridNodeSmallEvent, t, Set.mem_ofPred_eq] using hz.2
      have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      simpa only [Set.mem_ofPred_eq, norm_initialHiddenKickCompactifiedChordScoreEuclideanVector,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hsquare
    exact (measure_mono hsubset).trans (by simpa only [endpoint, shared, L, charge, t]
      using hfixed)
  dsimp only
  exact measure_compactifiedExactScoreEndpointSmallEvent_le_of_grid_uniform_on_shared_event
    B A W H hB hA hW target hn hN u shared charge hnode

#print axioms measure_compactifiedExactScoreEndpointSmallEvent_le_sharedEnergyBand_atlas

end

end MMNNTrain
