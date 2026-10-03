import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualCompactifiedChordDeterminantEnergyTail
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordCommonEnergyFrequencyUnitTailConcrete

/-!
The literal frozen-residual determinant route to the compactified-chord score tail.

The transferred determinant event supplies the lower common-energy tail.  The
existing output-bias/amplitude/residual estimate supplies its upper tail, and
the resulting two-sided band is fed to the normal-volume score atlas.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The transferred literal frozen-residual determinant floor controls the
small-score tail after the existing common-energy upper tail and volume-atlas
estimate are substituted. -/
theorem
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_frozenResidualFiveGram_detEvent
    {n r M : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial) (x y : ℝ)
    (G : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    {kappa u referenceFloor rho coefficientSigma : ℝ}
    {environmentFailure amplitudeFailure : ℝ≥0∞}
    {amplitudeCap biasCap radius atlasSigma t : ℝ}
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2))
    (hatlasSigmaSq : atlasSigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * (kappa * u ^ 2)) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
        (B + target.coefficientSum) 1)
    (hatlasSigma : 0 < atlasSigma)
    (hkappa : 0 < kappa) (hu : 0 ≤ u) (hcoefficientSigma : 0 < coefficientSigma)
    (hdetFailure :
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
          (frozenResidualFiveRowGramDeterminantEvent n r M x y
            (referenceFloor - 600 * rho * (2 + rho) ^ 4))ᶜ ≤ environmentFailure)
    (hcoefficientSigmaLower : coefficientSigma ^ 2 ≤ (1 / 3 : ℝ) *
      ((referenceFloor - 600 * rho * (2 + rho) ^ 4) / (5 : ℝ) ^ 4))
    (hgood : ∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M x y
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) (G e)ᶜ ≤
          amplitudeFailure)
    (hlower : ∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M x y
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r, ∀ xi ∈ G e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        compactifiedChordConditionalCoefficientEnergy n r M target x y e xi)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hbiasCap : 0 ≤ biasCap)
    (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      (environmentFailure +
        (amplitudeFailure +
          (ENNReal.ofReal ((√(2 * Real.pi) * coefficientSigma)⁻¹) *
            ENNReal.ofReal (2 * u)) ^ 5) +
        (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
            (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2))) +
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      (ENNReal.ofReal ((√(2 * Real.pi) * atlasSigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
            (B + target.coefficientSum) 1)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energyFloor := kappa * u ^ 2
  let energyCeiling := amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2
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
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      energyFloor energyCeiling)
  have hraw : ∀ z, raw z = conditional z := by
    intro z
    simpa only [raw, conditional, compactifiedChordConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy,
      frozenHiddenTaylorStandardizedConditionalCoefficient,
      frozenHiddenTaylorConditionalCoefficientEnergy] using
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy_compactifiedChord_eq
        hn z target.eval x y
  have hsubset : bandᶜ ⊆
      {z | conditional z ≤ energyFloor} ∪ {z | energyCeiling < raw z} := by
    intro z hz
    change ¬ (energyFloor ≤ raw z ∧ raw z ≤ energyCeiling) at hz
    by_cases hfloor : energyFloor ≤ raw z
    · right
      exact lt_of_not_ge fun hceiling ↦ hz ⟨hfloor, hceiling⟩
    · left
      change conditional z ≤ energyFloor
      rw [← hraw z]
      exact (lt_of_not_ge hfloor).le
  have hlowerTail : μ {z | conditional z ≤ energyFloor} ≤
      environmentFailure +
        (amplitudeFailure +
          (ENNReal.ofReal ((√(2 * Real.pi) * coefficientSigma)⁻¹) *
            ENNReal.ofReal (2 * u)) ^ 5) := by
    simpa only [μ, conditional, energyFloor] using
      measure_compactifiedChordEnergy_le_of_frozenResidualFiveGram_detEvent
        (M := M) hn target x y G hkappa hu hcoefficientSigma hdetFailure
        hcoefficientSigmaLower hgood hlower
  have hupperTail : μ {z | energyCeiling < raw z} ≤
      ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
          (2 * (trainableVariance n : ℝ)))) +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2) := by
    simpa only [μ, energyCeiling, raw] using
      measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias
        (M := M) hn target x y hamplitudeCap hbiasCap hradius
  have hband : μ bandᶜ ≤
      (environmentFailure +
        (amplitudeFailure +
          (ENNReal.ofReal ((√(2 * Real.pi) * coefficientSigma)⁻¹) *
            ENNReal.ofReal (2 * u)) ^ 5)) +
        (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
            (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)) := by
    calc
      μ bandᶜ ≤ μ ({z | conditional z ≤ energyFloor} ∪
          {z | energyCeiling < raw z}) := measure_mono hsubset
      _ ≤ μ {z | conditional z ≤ energyFloor} +
          μ {z | energyCeiling < raw z} := measure_union_le _ _
      _ ≤ _ := add_le_add hlowerTail hupperTail
  have hscore := measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_commonEnergyBand
    B A W H M target x y hn hcenter hB hA hW hH hrank
      (show 0 ≤ energyFloor by exact mul_nonneg hkappa.le (sq_nonneg u))
      (energyCeiling := energyCeiling) (sigma := atlasSigma) hT hatlasSigmaSq ht hthreshold
      hatlasSigma
  have hscore' :
      μ {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
        μ bandᶜ +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
            (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          (ENNReal.ofReal ((√(2 * Real.pi) * atlasSigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
                (B + target.coefficientSum) 1)))) ^ 5 := by
    simpa only [μ, band, energyFloor, energyCeiling] using hscore
  calc
    μ {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
        μ bandᶜ +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
            (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          (ENNReal.ofReal ((√(2 * Real.pi) * atlasSigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
                (B + target.coefficientSum) 1)))) ^ 5 := hscore'
    _ ≤ _ := by gcongr

end

end MMNNTrain
