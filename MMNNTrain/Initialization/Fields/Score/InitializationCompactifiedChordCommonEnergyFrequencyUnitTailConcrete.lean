import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordCommonEnergyFrequencyUnitTail
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeResidualUpperTail

/-!
Concrete upper-tail closure for the frequency-supported common-energy route.

The frequency-unit interface keeps the upper common-energy charge as an
explicit hypothesis.  For the literal compactified chord, the existing
coordinate/amplitude/residual estimate supplies that charge directly.  This
facade removes only this bookkeeping premise; the fibrewise lower tail and
the atlas calibration remain explicit.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The frequency-supported compactified-score small ball with its canonical
common-energy upper tail substituted for the abstract upper-tail premise. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand_frequencyUnit_outputBias
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    {energyFloor sigma t c : ℝ}
    {amplitudeCap biasCap radius : ℝ}
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2))
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
        (B + target.coefficientSum) 1)
    (hfiber : ∀ e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤
          energyFloor} ≤ ENNReal.ofReal c)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hbiasCap : 0 ≤ biasCap)
    (hradius : 0 < radius) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      ENNReal.ofReal c +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
          (2 * (trainableVariance n : ℝ)))) +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
              (B + target.coefficientSum) 1)))) ^ 5 := by
  let energyCeiling : ℝ :=
    amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
  let upper : ℝ≥0∞ :=
    ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
      (2 * (trainableVariance n : ℝ)))) +
      ENNReal.ofReal (∑ _k : Fin n,
        2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
      ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)
  have hupper :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ upper := by
    simpa only [energyCeiling, upper] using
      (measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias
        hn target x y hamplitudeCap hbiasCap hradius)
  have htail :=
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand_frequencyUnit
      B A W H M target x y hn hcenter hB hA hW hH hrank henergyFloor
      (energyCeiling := energyCeiling) hsigmaSq hT ht hthreshold hsigma hfiber hupper
  simpa only [energyCeiling, upper, add_assoc] using htail

end

end MMNNTrain
