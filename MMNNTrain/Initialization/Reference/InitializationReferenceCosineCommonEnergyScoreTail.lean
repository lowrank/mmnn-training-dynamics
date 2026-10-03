import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordCommonEnergyFrequencyUnitTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinor

/-!
The reference-cosine common-energy route to the compactified kick score.

The finite-rank covariance Markov estimate and a contractive finite
reference-cosine analysis already give a literal fibrewise lower tail for
common coefficient energy.  The normal-volume atlas consumes exactly such a
fibre tail.  This module composes those existing results for an arbitrary
finite row combination, so the all-cosine and selected-five-row routes share
one proof.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- On an environment event with a contractive reference-cosine row
combination and a uniform fifth singular-value margin, the finite-rank
covariance Markov bound supplies the common-energy input for the
normal-volume atlas.  Thus the actual compactified kick-score tail has one
environmental charge, three explicit amplitude charges, the separate
common-energy upper-tail charge, and the pre-existing atlas charges.

No Hilbert-space Bernstein inequality is assumed: the covariance charge is
the exact finite-rank Markov term `2 / (9 n covarianceRadius²)`. -/
theorem
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_referenceCosine_rowCombination_on
    {m n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (P : NonAmplitudeEnvironment n r → Matrix (Fin m) (Fin n) ℝ)
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling sigma t u : ℝ}
    {d : ℝ≥0∞}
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
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) + d +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
              (B + target.coefficientSum) 1)))) ^ 5 := by
  apply measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand_on
    B A W H M target x y E hE hn hcenter hB hA hW hH hrank henergyFloor hsigmaSq hT ht
    hthreshold hsigma
  · intro e he
    let v : ℝ → ℝ := nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
    have hv : Continuous v := by
      simpa only [v] using continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
    letI : FiniteDimensional ℝ
        (frozenHiddenTaylorCosineFeatureSpan n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
      finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
    change
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
          (physicalInitialAmplitudeOfEuclidean xi) target.eval v ≤ energyFloor} ≤ _
    have hsectionScale : (1 / 3 : ℝ) / envelopeRadius ^ 2 =
        (1 / 3 : ℝ) * 1 ^ 2 / envelopeRadius ^ 2 := by ring
    rw [hsectionScale]
    apply measure_frozenConditionalEnergy_le_of_markov_finiteTests_zeroBounds
      (covarianceRadius := covarianceRadius) (biasCap := biasCap)
      (targetCap := target.coefficientSum) (sectionCap := 1)
      (envelopeRadius := envelopeRadius) (q := energyFloor) (sigma := sigma)
      (u := u) hn e target.eval v target.continuous_eval hv
      (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
        (n := n) (r := r) (M := M) e (P e))
      (frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination_of_rowContraction
        e (P e) (hrowContraction e he))
      hcovarianceRadius hbiasCap target.coefficientSum_nonneg (by norm_num)
    · exact hbias e he
    · intro s _
      simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
        target.norm_eval_le_coefficient_sum s
    · intro s _
      simpa only [v] using
        abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
          hn e (hfrequency e he) x y s
    · exact henvelopeRadius
    · exact hu
    · exact hsigma
    · simpa only [mul_one] using hbudget
    · exact hsingular e he
  · exact hupper

/-- The selected five-row reference-cosine minor gives the same literal
compactified kick-score tail.  This is the direct endpoint of the measurable
minor route: row contraction follows from injectivity of the selected rows,
while the fifth singular-value margin remains the one analytic input. -/
theorem
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_referenceCosineFiveRowMinor_on
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (s : Fin 5 → Fin n) (hs : Function.Injective s)
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling sigma t u : ℝ}
    {d : ℝ≥0∞}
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
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) 4)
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
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) + d +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
              (B + target.coefficientSum) 1)))) ^ 5 := by
  apply
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_referenceCosine_rowCombination_on
    (m := 5) B A W H M target x y E hE
    (fun _ ↦ frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s)
    hn hcenter hB hA hW hH hrank henergyFloor hsigmaSq hT ht hthreshold hfrequency
    hcovarianceRadius hbiasCap hbias henvelopeRadius hu hsigma hbudget
  · intro e he a
    exact frozenHiddenTaylorConditionalReferenceCosineFiveRowSelection_rowContraction s hs a
  · intro e he
    rw [← frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_eq_exact]
    exact hsingular e he
  · exact hupper

end

end MMNNTrain
