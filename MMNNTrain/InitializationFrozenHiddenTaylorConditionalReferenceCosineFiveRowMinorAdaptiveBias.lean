import MMNNTrain.InitializationCompactifiedChordConditionalAmplitudeResidualUpperTail
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveEvent

/-!
The adaptive five-row minor reduction with a realizable output-bias cutoff.

The finite selected minor is used only fibrewise.  Intersecting its event with
the ordinary output-bias cap removes the impossible global bias-bound premise
and charges precisely the already available one-dimensional Gaussian tail.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

local notation "adaptiveMinorSingularLower" =>
  frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_lower_of_det_trace

/-- A measurable frequency-supported event carrying the adaptive determinant
certificate gives a compactified coefficient-energy lower tail.  The chosen
row selector is only a fibrewise witness, so no selector measurability is
required. -/
theorem measure_compactifiedChordConditionalCoefficientEnergy_le_of_adaptiveFiveRowMinor_on
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hfrequency : ∀ e ∈ E, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {covarianceRadius biasCap envelopeRadius q delta sigma u : ℝ}
    (hdelta : 0 < delta)
    (hminor : ∀ e ∈ E,
      e ∈ frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y delta)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ E, |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤
        biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  let P : NonAmplitudeEnvironment n r → Matrix (Fin 5) (Fin n) ℝ := fun e ↦
    frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection
        (n := n) (r := r) (M := M) hn x y delta e)
  apply
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_rowCombination_frequencyUnit_on
      (m := 5) (M := M) hn target x y E hE hfrequency P hcovarianceRadius hbiasCap
      (fun e he a ↦ by
        exact frozenHiddenTaylorConditionalReferenceCosineFiveRowSelection_rowContraction
          _ (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection_spec
            hn x y delta e (hminor e he)).1 a)
      hbias henvelopeRadius hu hsigma hbudget
  intro e he
  let s := frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection
    (n := n) (r := r) (M := M) hn x y delta e
  have hs := frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection_spec
    hn x y delta e (hminor e he)
  have htrace := trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five_div
    (M := M) hn e x y s (hfrequency e he)
  have htraceCap : 0 < 5 / (n : ℝ) := by
    exact div_pos (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hn)
  change sigma ≤ LinearMap.singularValues
    ((Real.sqrt (1 / 3 : ℝ) •
      (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
        (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
          (n := n) (r := r) (M := M) e
          (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s))).comp
        (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))).toLinearMap)
      4
  rw [← frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_eq_exact]
  exact adaptiveMinorSingularLower e _ _ s hdelta hs.2 htrace htraceCap hsigma hsigmaSq

/-- After imposing the ordinary output-bias cap, the adaptive determinant
minor yields an unconditional coefficient-energy tail.  Its only unresolved
environmental charge is the measurable adaptive determinant complement. -/
theorem
    measure_compactifiedEnergy_adaptiveMinor_frequencyUnit_outputBias
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    {covarianceRadius biasCap envelopeRadius q delta sigma u : ℝ}
    (hdelta : 0 < delta) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap) (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)
          (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
            (n := n) (r := r) (M := M) x y delta)ᶜ +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  let F := nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r
  let A := frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
    (n := n) (r := r) (M := M) x y delta
  let G := nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r biasCap
  let E := (F ∩ A) ∩ G
  have hE : MeasurableSet E := by
    exact ((measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r).inter
      (measurableSet_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        x y delta)).inter
      (measurableSet_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r biasCap)
  let μ : Measure (NonAmplitudeEnvironment n r) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
  have htail : μ Eᶜ ≤
      μ Aᶜ + ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
    have hsubset : Eᶜ ⊆ Fᶜ ∪ (Aᶜ ∪ Gᶜ) := by
      intro e he
      change e ∉ (F ∩ A) ∩ G at he
      by_cases hf : e ∈ F
      · by_cases ha : e ∈ A
        · exact Or.inr (Or.inr fun hg ↦ he ⟨⟨hf, ha⟩, hg⟩)
        · exact Or.inr (Or.inl ha)
      · exact Or.inl hf
    have hAG : μ (Aᶜ ∪ Gᶜ) ≤ μ Aᶜ + μ Gᶜ := measure_union_le _ _
    have hGtail : μ Gᶜ ≤
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
      simpa only [μ, G] using
        measure_map_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent_compl_le n r hbiasCap
    calc
      μ Eᶜ ≤ μ (Fᶜ ∪ (Aᶜ ∪ Gᶜ)) := measure_mono hsubset
      _ ≤ μ Fᶜ + μ (Aᶜ ∪ Gᶜ) := measure_union_le _ _
      _ ≤ μ Fᶜ + (μ Aᶜ + μ Gᶜ) := add_le_add (le_refl _) hAG
      _ ≤ μ Fᶜ +
          (μ Aᶜ + ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
            (2 * (trainableVariance n : ℝ))))) := by
            exact add_le_add (le_refl _) (add_le_add (le_refl _) hGtail)
      _ = μ Aᶜ + ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
            (2 * (trainableVariance n : ℝ)))) := by
            rw [show F = nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r by rfl,
              measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero,
              zero_add]
  have henergy :=
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_adaptiveFiveRowMinor_on
    (M := M) hn target x y E hE (fun e he ↦ by
      change e ∈ (F ∩ A) ∩ G at he
      exact he.1.1) hdelta
    (fun e he ↦ by
      change e ∈ (F ∩ A) ∩ G at he
      exact he.1.2) hcovarianceRadius hbiasCap
    (fun e he ↦ by
      change e ∈ (F ∩ A) ∩ G at he
      exact le_of_lt he.2) henvelopeRadius hu hsigma hbudget hsigmaSq
  exact henergy.trans (add_le_add_left (by simpa only [μ] using htail) _)

/-- The adaptive-minor lower tail and the explicit residual upper tail control
the literal compactified common-energy band.  This is the exact band event
consumed by the later score-transfer layer; its determinant term remains
explicit rather than being hidden in a conditional interface. -/
theorem
    measure_preimage_compactifiedChordCommonEnergyBand_compl_le_of_adaptiveFiveRowMinor
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    {covarianceRadius biasCap envelopeRadius q delta sigma u : ℝ}
    (hdelta : 0 < delta) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap) (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4)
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
          (nonAmplitudeEnvironmentTuple n r)
          (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
            (n := n) (r := r) (M := M) x y delta)ᶜ +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5)) +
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
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M
          z).fst)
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
    by_cases hfloor : q ≤ raw z
    · right
      exact lt_of_not_ge fun hceiling ↦ hz ⟨hfloor, hceiling⟩
    · left
      change conditional z ≤ q
      rw [← hraw z]
      exact (lt_of_not_ge hfloor).le
  have hlower : μ {z | conditional z ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)
          (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
            (n := n) (r := r) (M := M) x y delta)ᶜ +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * u)) ^ 5) := by
    simpa only [μ, conditional] using
      measure_compactifiedEnergy_adaptiveMinor_frequencyUnit_outputBias
        (M := M) hn target x y hdelta hcovarianceRadius hbiasCap henvelopeRadius hu hsigma
        hbudget hsigmaSq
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

end

end MMNNTrain
