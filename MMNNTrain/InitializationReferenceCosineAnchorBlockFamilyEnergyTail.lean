import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveBias
import MMNNTrain.InitializationReferenceCosineAnchorBlockFamilyAdaptiveTail
import MMNNTrain.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall

/-!
The literal compactified coefficient-energy tail from a family of disjoint
anchor blocks.

Once the analytic argument supplies a common-environment event and a uniform
one-block failure charge, the adaptive determinant charge in the existing
energy tail becomes `P(Aᶜ) + q^m`.  No width-uniform estimate for either
displayed term is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Disjoint anchor blocks replace the adaptive determinant charge in the
literal compactified coefficient-energy tail by `P(Aᶜ) + q^m`.  The remaining
terms are the existing covariance, residual-envelope, and Gaussian small-ball
charges. -/
theorem measure_compactifiedEnergy_anchorBlockFamily_frequencyUnit_outputBias
    {n r M m : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j))
    (x y : ℝ) (s : ∀ i : Fin m, Fin 5 → Fin n)
    (hs : ∀ i, Function.Injective (s i))
    (hanchor : ∀ i j, s i j ∈ blocks i)
    {a : Fin m → ℝ} {anchorFailure : ℝ≥0∞} {d : ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hfloor : ∀ i,
      d ≤ (a i / (5 * ((blocks i).card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5)
    {A : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    (hA : MeasurableSet A)
    (hsmall : ∀ i, ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((fun rows ↦ initializationOuterFeatureAnchorBlockFamilyProjection
          (r := r) blocks rows i) ⁻¹'
          (Prod.mk e ⁻¹'
            (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i))ᶜ)) ≤ anchorFailure)
    {q covarianceRadius biasCap envelopeRadius sigma u : ℝ}
    (hdelta : 0 < d) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap) (henvelopeRadius : 0 < envelopeRadius)
    (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ d / (5 / (n : ℝ)) ^ 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + anchorFailure ^ m) +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
              (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                ENNReal.ofReal (2 * u)) ^ 5) := by
  have hadaptive_raw :=
    measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_anchorBlockFamily
      (r := r) (M := M) hn blocks hdisjoint x y s hs hanchor ha hfloor hA hsmall
  have hadaptive :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)
          (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
            (n := n) (r := r) (M := M) x y d)ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + anchorFailure ^ m := by
    simpa [Finset.prod_const, Fintype.card_fin] using hadaptive_raw
  have henergy := measure_compactifiedEnergy_adaptiveMinor_frequencyUnit_outputBias
    (r := r) (M := M) hn target x y hdelta hcovarianceRadius hbiasCap henvelopeRadius hu hsigma
      hbudget hsigmaSq
  exact henergy.trans (add_le_add (add_le_add hadaptive (le_refl _)) (le_refl _))

/-- The same amplified determinant charge controls the literal two-sided
compactified common-energy band.  This is the direct input consumed by the
normal-volume score atlas. -/
theorem measure_preimage_compactifiedChordCommonEnergyBand_compl_le_of_anchorBlockFamily
    {n r M m : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j))
    (x y : ℝ) (s : ∀ i : Fin m, Fin 5 → Fin n)
    (hs : ∀ i, Function.Injective (s i))
    (hanchor : ∀ i j, s i j ∈ blocks i)
    {a : Fin m → ℝ} {anchorFailure : ℝ≥0∞} {d : ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hfloor : ∀ i,
      d ≤ (a i / (5 * ((blocks i).card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5)
    {A : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    (hA : MeasurableSet A)
    (hsmall : ∀ i, ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((fun rows ↦ initializationOuterFeatureAnchorBlockFamilyProjection
          (r := r) blocks rows i) ⁻¹'
          (Prod.mk e ⁻¹'
            (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i))ᶜ)) ≤ anchorFailure)
    {q covarianceRadius biasCap envelopeRadius sigma u : ℝ}
    (hdelta : 0 < d) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap) (henvelopeRadius : 0 < envelopeRadius)
    (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ d / (5 / (n : ℝ)) ^ 4)
    {amplitudeCap radius : ℝ} (hamplitudeCap : 0 ≤ amplitudeCap)
    (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹'
        (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) q
          (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)))ᶜ ≤
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + anchorFailure ^ m) +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
              (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
                ENNReal.ofReal (2 * u)) ^ 5)) +
        (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)) := by
  have hadaptive_raw :=
    measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_anchorBlockFamily
      (r := r) (M := M) hn blocks hdisjoint x y s hs hanchor ha hfloor hA hsmall
  have hadaptive :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)
          (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
            (n := n) (r := r) (M := M) x y d)ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + anchorFailure ^ m := by
    simpa [Finset.prod_const, Fintype.card_fin] using hadaptive_raw
  have hband :=
    measure_preimage_compactifiedChordCommonEnergyBand_compl_le_of_adaptiveFiveRowMinor
      (r := r) (M := M) hn target x y hdelta hcovarianceRadius hbiasCap henvelopeRadius hu hsigma
        hbudget hsigmaSq hamplitudeCap hradius
  exact hband.trans
    (add_le_add (add_le_add (add_le_add hadaptive (le_refl _)) (le_refl _)) (le_refl _))

/-- The block-amplified common-energy band feeds directly into the literal
compactified kick-score small-ball tail.  Thus no separate block-family
transport is needed after an analytic one-block anchor-margin estimate. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_anchorBlockFamily
    {n r M m : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j))
    (x y : ℝ) (s : ∀ i : Fin m, Fin 5 → Fin n)
    (hs : ∀ i, Function.Injective (s i))
    (hanchor : ∀ i j, s i j ∈ blocks i)
    {a : Fin m → ℝ} {anchorFailure : ℝ≥0∞} {d : ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hfloor : ∀ i,
      d ≤ (a i / (5 * ((blocks i).card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5)
    {K : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    (hK : MeasurableSet K)
    (hsmall : ∀ i, ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ K → initializationOuterFeatureMatrixConditionalKernel n r e
        ((fun rows ↦ initializationOuterFeatureAnchorBlockFamilyProjection
          (r := r) blocks rows i) ⁻¹'
          (Prod.mk e ⁻¹'
            (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i))ᶜ)) ≤ anchorFailure)
    {energyFloor covarianceRadius biasCap envelopeRadius energySigma u : ℝ}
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
    (hdelta : 0 < d) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap) (henvelopeRadius : 0 < envelopeRadius)
    (hu : 0 ≤ u) (henergySigma : 0 < energySigma)
    (hbudget : energyFloor + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (henergySigmaSq : energySigma ^ 2 ≤ d / (5 / (n : ℝ)) ^ 4)
    (henergyCeiling : energyCeiling =
      amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      ((((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Kᶜ + anchorFailure ^ m) +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
              (ENNReal.ofReal ((√(2 * Real.pi) * energySigma)⁻¹) *
                ENNReal.ofReal (2 * u)) ^ 5)) +
        (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2))) +
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      (ENNReal.ofReal ((√(2 * Real.pi) * atlasSigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
            (B + target.coefficientSum) 1)))) ^ 5 := by
  have hband :=
    measure_preimage_compactifiedChordCommonEnergyBand_compl_le_of_anchorBlockFamily
      (M := M) hn target blocks hdisjoint x y s hs hanchor ha hfloor hK hsmall
        hdelta hcovarianceRadius hbiasCap henvelopeRadius hu henergySigma hbudget henergySigmaSq
        (amplitudeCap := amplitudeCap) (radius := radius) hamplitudeCap hradius
  have hband' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹'
          (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            energyFloor energyCeiling))ᶜ ≤
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Kᶜ + anchorFailure ^ m) +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
              (ENNReal.ofReal ((√(2 * Real.pi) * energySigma)⁻¹) *
                ENNReal.ofReal (2 * u)) ^ 5)) +
        (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)) := by
    simpa only [henergyCeiling] using hband
  have hscore := measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand
    B A W H M target x y hn hcenter hB hA hW hH hrank henergyFloor hT hatlasSigmaSq ht
      hthreshold hatlasSigma
  exact hscore.trans
      (add_le_add_left
        (add_le_add_left hband'
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal)))
      ((ENNReal.ofReal ((√(2 * Real.pi) * atlasSigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
            (B + target.coefficientSum) 1)))) ^ 5))

end

end MMNNTrain
