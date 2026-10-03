import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeTailTransport
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport

/-!
The compactified-chord common-energy tail on the almost-sure frequency chart.

For the replicated chord section, the normal-volume atlas is the viable
five-coordinate route: it uses one scalar common coefficient-energy band,
rather than a nonexistent positive five-by-five coefficient determinant.
This file removes the frequency-chart complement from that route exactly.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A fibrewise common-energy tail on an arbitrary measurable base event
transports through the normal-volume atlas.  The base-event complement is
retained explicitly; it is the form compatible with the manuscript's
five-margin and weighted-covariance good event. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand_on
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {energyFloor energyCeiling sigma t : ℝ} {c d : ℝ≥0∞}
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling) (ht : 0 ≤ t)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
        (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma)
    (hfiber : ∀ e ∈ E,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤
          energyFloor} ≤ c)
    (hupper :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ d) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)) Eᶜ + c + d +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
              (B + target.coefficientSum) 1)))) ^ 5 := by
  have hband := measure_preimage_compactifiedChordCommonEnergyBand_compl_le_of_on
    hn target x y E hE hfiber hupper
  have hscore := measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand
    B A W H M target x y hn hcenter hB hA hW hH hrank henergyFloor hT hsigmaSq ht hthreshold
    hsigma
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
            t ^ 2} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            ((fun z ↦
              (outerWeightMatrixEnvironmentTuple n r z,
                (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                  n r M z).fst)) ⁻¹'
              (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
                n r M target.eval
                (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
                energyFloor energyCeiling))ᶜ +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
            (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
                (B + target.coefficientSum) 1)))) ^ 5 := hscore
    _ ≤
        (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)) Eᶜ + c + d) +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
            (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
                (B + target.coefficientSum) 1)))) ^ 5 := by
          convert
            (add_le_add_right
              (add_le_add_right hband
                (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
                  (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal))
              )
              ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                  ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
                    (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
                      (B + target.coefficientSum) 1)))) ^ 5)) using 1 <;> ac_rfl

/-- A fibrewise lower tail on the almost-sure unit-frequency chart, together
with an upper tail, controls the actual compactified kick-score lower tail.
The only unproved probabilistic input is the displayed fibrewise lower tail
for the literal common coefficient energy. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand_frequencyUnit
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    {energyFloor energyCeiling sigma t : ℝ} {c d : ℝ≥0∞}
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling) (ht : 0 ≤ t)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
        (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma)
    (hfiber : ∀ e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤
          energyFloor} ≤ c)
    (hupper :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ d) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      c + d + ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
              (B + target.coefficientSum) 1)))) ^ 5 := by
  have htail := measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand_on
    B A W H M target x y (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    hn hcenter hB hA hW hH hrank henergyFloor hsigmaSq hT ht hthreshold hsigma hfiber hupper
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r))
          (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)ᶜ + c + d +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
            (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
                (B + target.coefficientSum) 1)))) ^ 5 := htail
    _ = c + d + ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
                (B + target.coefficientSum) 1)))) ^ 5 := by
          rw [measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero]
          simp

end

end MMNNTrain
