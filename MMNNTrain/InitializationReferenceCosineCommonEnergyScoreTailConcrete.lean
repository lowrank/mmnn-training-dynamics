import MMNNTrain.InitializationReferenceCosineCommonEnergyScoreTail
import MMNNTrain.InitializationCompactifiedChordConditionalAmplitudeResidualUpperTail

/-!
Concrete upper-tail closure for the reference-cosine common-energy route.

The finite reference-cosine lower-tail theorem keeps the upper common-energy
charge explicit because it is useful as a general interface.  For the literal
compactified chord, the existing output-bias/amplitude/residual estimate
supplies exactly that charge.  This wrapper removes only this bookkeeping
premise; the fibrewise lower-tail/singular-value input remains explicit.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The reference-cosine row-combination score tail with the canonical
compactified-chord upper-energy tail. -/
theorem
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_referenceCosine_rowCombination_frequencyUnit_outputBias
    {m n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (P : NonAmplitudeEnvironment n r → Matrix (Fin m) (Fin n) ℝ)
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling sigma t u : ℝ}
    {amplitudeCap radius : ℝ}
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
    (hfrequency : ∀ e ∈ E, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ E, |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : energyFloor + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hrowContraction : ∀ e ∈ E, ∀ a : Fin n → ℝ,
      ∑ i, (∑ k, P e i k * a k) ^ 2 ≤ ∑ k, a k ^ 2)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
            (n := n) (r := r) (M := M) e (P e))).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))).toLinearMap)
        4)
    (henergyCeiling : energyCeiling =
      amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) +
        (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
          (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
              (B + target.coefficientSum) 1)))) ^ 5 := by
  have hupper : (initializationProbabilitySpace n r : Measure
      (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤
      ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
        (2 * (trainableVariance n : ℝ)))) +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2) := by
    rw [henergyCeiling]
    exact measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias
      hn target x y hamplitudeCap hbiasCap hradius
  apply measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_referenceCosine_rowCombination_on
    B A W H M target x y E hE P hn hcenter hB hA hW hH hrank henergyFloor hsigmaSq hT ht
    hthreshold hfrequency hcovarianceRadius hbiasCap hbias henvelopeRadius hu hsigma hbudget
    hrowContraction hsingular hupper

end

end MMNNTrain
