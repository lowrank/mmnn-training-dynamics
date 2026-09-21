import MMNNTrain.InitializationReferenceCosineAnchorDirectEnergyTail
import MMNNTrain.InitializationCompactifiedChordConditionalAmplitudeResidualUpperTail
import MMNNTrain.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall

/-!
The literal anchor-column route to the two-sided common coefficient-energy
band.  The direct anchor margin supplies the lower tail without a
complementary-row concentration charge; the standard amplitude/residual
argument supplies the upper tail.  This is exactly the band consumed by the
normal-volume score atlas.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A literal anchor-column determinant margin yields the full compactified
common-energy-band estimate.  Its sole non-explicit environmental charge is
the complement of that anchor margin event. -/
theorem
    measure_preimage_compactifiedChordCommonEnergyBand_compl_le_of_anchorColumnDirectMargin
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (S : Finset (Fin n)) (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (hanchor : ∀ i, s i ∈ S)
    {a q delta covarianceRadius biasCap envelopeRadius sigma u : ℝ}
    (ha : 0 ≤ a) (hdelta : 0 < delta) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap) (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4)
    (hfloor : delta ≤ (a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5)
    {amplitudeCap radius : ℝ} (hamplitudeCap : 0 ≤ amplitudeCap) (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹'
        (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) q
          (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)))ᶜ ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureAnchorRows n r S z))
          (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
            (n := n) (r := r) (M := M) S x y a s)ᶜ +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
              (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                ENNReal.ofReal (2 * u)) ^ 5)) +
        (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let C := amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
  let raw := fun z : InitializationCoordinate n r → ℝ ↦
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
  let conditional := fun z : InitializationCoordinate n r → ℝ ↦
    compactifiedChordConditionalCoefficientEnergy n r M target x y
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let band := (fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)) ⁻¹'
    (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) q C)
  have hraw : ∀ z, raw z = conditional z := by
    intro z
    simpa only [raw, conditional, compactifiedChordConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficient,
      frozenHiddenTaylorConditionalCoefficientEnergy] using
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_compactifiedChord_eq
        hn z target.eval x y
  have hsubset : bandᶜ ⊆ {z | conditional z ≤ q} ∪ {z | C < raw z} := by
    intro z hz
    change ¬ (q ≤ raw z ∧ raw z ≤ C) at hz
    by_cases hfloor' : q ≤ raw z
    · right
      exact lt_of_not_ge fun hceiling ↦ hz ⟨hfloor', hceiling⟩
    · left
      change conditional z ≤ q
      rw [← hraw z]
      exact (lt_of_not_ge hfloor').le
  have hlower : μ {z | conditional z ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureAnchorRows n r S z))
          (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
            (n := n) (r := r) (M := M) S x y a s)ᶜ +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
              (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                ENNReal.ofReal (2 * u)) ^ 5) := by
    simpa only [μ, conditional] using
      measure_compactifiedEnergy_anchorColumnDirectMargin_frequencyUnit_outputBias
        (M := M) hn target x y S s hs hanchor ha hdelta hcovarianceRadius hbiasCap
        henvelopeRadius hu hsigma hbudget hsigmaSq hfloor
  have hupper : μ {z | C < raw z} ≤
      ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2) := by
    simpa only [μ, C, raw] using
      measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias
        (M := M) hn target x y hamplitudeCap hbiasCap hradius
  change μ bandᶜ ≤ _
  calc
    μ bandᶜ ≤ μ ({z | conditional z ≤ q} ∪ {z | C < raw z}) := measure_mono hsubset
    _ ≤ μ {z | conditional z ≤ q} + μ {z | C < raw z} := measure_union_le _ _
    _ ≤ _ := add_le_add hlower hupper

/-- The direct anchor-column margin route reaches the actual five-coordinate
compactified score.  All remaining quantities in the conclusion are explicit
standard tails, except for the displayed anchor-margin-event complement. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_anchorColumnDirectMargin
    {n r M : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial) (x y : ℝ)
    (S : Finset (Fin n)) (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (hanchor : ∀ i, s i ∈ S)
    {a energyFloor delta covarianceRadius biasCap envelopeRadius energySigma u : ℝ}
    {energyCeiling amplitudeCap radius atlasSigma t : ℝ}
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hatlasSigmaSq : atlasSigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
        (B + target.coefficientSum) 1)
    (hatlasSigma : 0 < atlasSigma)
    (ha : 0 ≤ a) (hdelta : 0 < delta) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap) (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (henergySigma : 0 < energySigma)
    (hbudget : energyFloor + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (henergySigmaSq : energySigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4)
    (henergyCeiling : energyCeiling =
      amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)
    (hfloor : delta ≤ (a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureAnchorRows n r S z))
          (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
            (n := n) (r := r) (M := M) S x y a s)ᶜ +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
              (ENNReal.ofReal ((√(2 * Real.pi) * energySigma)⁻¹) *
                ENNReal.ofReal (2 * u)) ^ 5)) +
        (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)) +
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      (ENNReal.ofReal ((√(2 * Real.pi) * atlasSigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
            (B + target.coefficientSum) 1)))) ^ 5 := by
  have hband :=
    measure_preimage_compactifiedChordCommonEnergyBand_compl_le_of_anchorColumnDirectMargin
      (r := r) (M := M) hn target x y S s hs hanchor ha hdelta hcovarianceRadius hbiasCap
      henvelopeRadius hu henergySigma hbudget henergySigmaSq hfloor hamplitudeCap hradius
  have hscore := measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand
    B A W H M target x y hn hcenter hB hA hW hH hrank henergyFloor hT hatlasSigmaSq ht
      hthreshold hatlasSigma
  rw [henergyCeiling] at hscore
  exact hscore.trans
    (add_le_add_left
      (add_le_add_left hband
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal)))
      ((ENNReal.ofReal ((√(2 * Real.pi) * atlasSigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
            (B + target.coefficientSum) 1)))) ^ 5))

end

end MMNNTrain
