import MMNNTrain.InitializationCompactifiedActualScoreSharedEventFiniteNet
import MMNNTrain.InitializationKernelAdaptedChordResidualOverflow
import MMNNTrain.InitializationCompactifiedChordConditionalAmplitudeTailTransport

/-!
# One energy band for all literal compactified-score grid nodes

The unmultiplied frozen residual controls every compactified chord section
on the unit-frequency event. A single standardized-amplitude cap therefore
gives one upper coefficient-energy ceiling on the whole endpoint square.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A coordinate cap and an unmultiplied residual cap bound the common
coefficient energy simultaneously at every compactified endpoint. -/
theorem initializationCommonSectionEnergy_compactifiedChord_le_of_shared_caps
    {n r M : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) {amplitudeCap residualCap : ℝ}
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hamplitude : ∀ k, |EuclideanSpace.equiv (Fin n) ℝ
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k| ≤ amplitudeCap)
    (hresidual : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ residualCap)
    (p : CompactifiedChordEndpoint) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ≤ amplitudeCap ^ 2 * residualCap ^ 2 := by
  rw [initializationCommonSectionEnergy_compactifiedChord_eq_conditional hn]
  have hcap := compactifiedChordConditionalCoefficientEnergy_le_of_standardized_cap
    (M := M) hn (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    target p.1.1 p.1.2 hamplitudeCap hamplitude
  have hsection := norm_frozenHiddenTaylorConditionalResidualSectionL2_compactified_le_unmultiplied
    (M := M) hn (nonAmplitudeEnvironmentTuple n r z) hfrequency target
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p
  calc
    compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
      amplitudeCap ^ 2 * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
          (nonAmplitudeEnvironmentTuple n r z)) target.continuous_eval
        (by
          unfold nonAmplitudeEnvironmentCompactifiedChordSection
          exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r
            p.1.1 p.1.2 (outerWeightMatrixEnvironmentTuple n r
              (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))))‖ ^ 2 :=
      hcap
    _ ≤ amplitudeCap ^ 2 * residualCap ^ 2 := by
      gcongr
      exact hsection.trans hresidual

#print axioms initializationCommonSectionEnergy_compactifiedChord_le_of_shared_caps

/-- One pathwise good event carrying the coefficient-energy floor, the
endpoint-uniform upper caps, and the scaled factorial Taylor event. -/
def initializationCompactifiedActualScoreSharedEnergyBandEvent
    (n r M : ℕ) (target : RealTrigPolynomial)
    (energyFloor amplitudeCap residualCap B A W H L : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | (∀ p : CompactifiedChordEndpoint,
      energyFloor ≤
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
          n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
            n r 5 p.1.1 p.1.2)
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ∧
    nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r ∧
    (∀ k, |EuclideanSpace.equiv (Fin n) ℝ
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k| ≤ amplitudeCap) ∧
    ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ residualCap ∧
    z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L}

/-- The shared event lies in every node's common-energy band and in the
Taylor-good event, exactly as required by the shared atlas-grid theorem. -/
theorem initializationCompactifiedActualScoreSharedEnergyBandEvent_subset_node_band
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (energyFloor amplitudeCap residualCap B A W H L : ℝ)
    (hamplitudeCap : 0 ≤ amplitudeCap) (p : CompactifiedChordEndpoint) :
    initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
        energyFloor amplitudeCap residualCap B A W H L ⊆
      (fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹'
        initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
            n r 5 p.1.1 p.1.2) energyFloor (amplitudeCap ^ 2 * residualCap ^ 2) ∩
        initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L := by
  intro z hz
  refine ⟨⟨hz.1 p, ?_⟩, hz.2.2.2.2⟩
  exact initializationCommonSectionEnergy_compactifiedChord_le_of_shared_caps hn z target
    hamplitudeCap hz.2.1 hz.2.2.1 hz.2.2.2.1 p

#print axioms initializationCompactifiedActualScoreSharedEnergyBandEvent_subset_node_band

/-- The complement of the shared band pays each global failure once. The
only supplied inputs are the already established continuum lower-energy
tail and the unmultiplied-residual tail at the chosen radius. -/
theorem measure_initializationCompactifiedActualScoreSharedEnergyBandEvent_compl_le
    {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (target : RealTrigPolynomial)
    (energyFloor amplitudeCap residualCap B A W H : ℝ) {delta : ℝ}
    (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 20 * (r : ℝ))
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {lowerCharge residualCharge : ℝ≥0∞}
    (hlower :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              energyFloor} ≤ lowerCharge)
    (hresidual :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | residualCap < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖} ≤ residualCharge) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
        energyFloor amplitudeCap residualCap B A W H
          (factorialCauchyAllOrderCalibrationAmplitude r delta))ᶜ ≤
      lowerCharge +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        residualCharge +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let lowerBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∃ p : CompactifiedChordEndpoint,
      compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor}
  let frequencyBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | nonAmplitudeEnvironmentTuple n r z ∉
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r}
  let amplitudeBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∃ k : Fin n,
      amplitudeCap < |EuclideanSpace.equiv (Fin n) ℝ
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k|}
  let residualBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | residualCap < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖}
  let taylorBad : Set (InitializationCoordinate n r → ℝ) :=
    (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H
      (factorialCauchyAllOrderCalibrationAmplitude r delta))ᶜ
  have hcover :
      (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
        energyFloor amplitudeCap residualCap B A W H
          (factorialCauchyAllOrderCalibrationAmplitude r delta))ᶜ ⊆
        lowerBad ∪ frequencyBad ∪ amplitudeBad ∪ residualBad ∪ taylorBad := by
    intro z hz
    by_cases hfloor : ∀ p : CompactifiedChordEndpoint,
        energyFloor ≤
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
            n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)
    · by_cases hfreq : nonAmplitudeEnvironmentTuple n r z ∈
          nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r
      · by_cases hamp : ∀ k : Fin n,
            |EuclideanSpace.equiv (Fin n) ℝ
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k| ≤
                amplitudeCap
        · by_cases hres : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
              (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ residualCap
          · right
            change z ∉ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
              n r B A W H (factorialCauchyAllOrderCalibrationAmplitude r delta)
            intro hgood
            exact hz ⟨hfloor, hfreq, hamp, hres, hgood⟩
          · left; right
            exact lt_of_not_ge hres
        · left; left; right
          obtain ⟨k, hk⟩ := not_forall.mp hamp
          exact ⟨k, lt_of_not_ge hk⟩
      · left; left; left; right; exact hfreq
    · left; left; left; left
      obtain ⟨p, hp⟩ := not_forall.mp hfloor
      refine ⟨p, ?_⟩
      have hraw := initializationCommonSectionEnergy_compactifiedChord_eq_conditional
        (M := M) hn z target p.1.1 p.1.2
      rw [hraw] at hp
      exact (lt_of_not_ge hp).le
  have hfrequency : μ frequencyBad = 0 := by
    have hmeas : Measurable (nonAmplitudeEnvironmentTuple n r) := by
      unfold nonAmplitudeEnvironmentTuple
      exact measurable_pi_lambda _ fun j ↦
        measurable_pi_apply (j : InitializationCoordinate n r)
    change μ ((nonAmplitudeEnvironmentTuple n r) ⁻¹'
      (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)ᶜ) = 0
    rw [← Measure.map_apply hmeas
      (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r).compl]
    exact measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero n r
  have hamplitude : μ amplitudeBad ≤
      ENNReal.ofReal (∑ _k : Fin n,
        2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) := by
    have hmeas := measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r
    change μ ((initializationStandardizedOutputAmplitudeEuclideanVector n r) ⁻¹'
      compactifiedChordStandardizedAmplitudeCoordinateBadEvent n amplitudeCap) ≤ _
    rw [← Measure.map_apply hmeas
      (measurableSet_compactifiedChordStandardizedAmplitudeCoordinateBadEvent
        n amplitudeCap)]
    exact measure_map_compactifiedChordStandardizedAmplitudeCoordinateBadEvent_le
      n r hn hamplitudeCap
  have htaylor : μ taylorBad ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) := by
    exact initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
      n r B A W H hn hr hdelta hdeltaSmall hB hA hW hH
  calc
    μ (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
        energyFloor amplitudeCap residualCap B A W H
          (factorialCauchyAllOrderCalibrationAmplitude r delta))ᶜ ≤
      μ (lowerBad ∪ frequencyBad ∪ amplitudeBad ∪ residualBad ∪ taylorBad) :=
        measure_mono hcover
    _ ≤ μ lowerBad + μ frequencyBad + μ amplitudeBad + μ residualBad + μ taylorBad := by
      calc
        μ (lowerBad ∪ frequencyBad ∪ amplitudeBad ∪ residualBad ∪ taylorBad) ≤
          μ (lowerBad ∪ frequencyBad ∪ amplitudeBad ∪ residualBad) + μ taylorBad :=
            measure_union_le _ _
        _ ≤ μ (lowerBad ∪ frequencyBad ∪ amplitudeBad) + μ residualBad + μ taylorBad := by
          gcongr
          exact measure_union_le _ _
        _ ≤ μ (lowerBad ∪ frequencyBad) + μ amplitudeBad + μ residualBad +
            μ taylorBad := by
          gcongr
          exact measure_union_le _ _
        _ ≤ μ lowerBad + μ frequencyBad + μ amplitudeBad + μ residualBad +
            μ taylorBad := by
          gcongr
          exact measure_union_le _ _
    _ ≤ lowerCharge +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        residualCharge +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) := by
      rw [hfrequency, add_zero]
      exact add_le_add (add_le_add (add_le_add hlower hamplitude) hresidual) htaylor

#print axioms measure_initializationCompactifiedActualScoreSharedEnergyBandEvent_compl_le

/-- The existing joint residual-norm tail discharges the remaining upper-band
probability input; only the continuum lower-energy charge is supplied. -/
theorem measure_sharedActualScoreEnergyBand_compl_le_of_goodEnvironment
    {n r M N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (target : RealTrigPolynomial)
    (energyFloor amplitudeCap B A W H deltaEnv Benv D : ℝ) {delta : ℝ}
    (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 20 * (r : ℝ))
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hBenv : 0 ≤ Benv) (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    {lowerCharge : ℝ≥0∞}
    (hlower :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              energyFloor} ≤ lowerCharge) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
        energyFloor amplitudeCap
          (Benv + target.coefficientSum + frozenResidualNormLogarithmicRadius n D)
        B A W H (factorialCauchyAllOrderCalibrationAmplitude r delta))ᶜ ≤
      lowerCharge +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M N deltaEnv Benv +
          ENNReal.ofReal (logarithmicTailTolerance n D)) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) := by
  have hresidual := measure_frozenResidualUnmultipliedNormFailure_le_of_goodEnvironment
    (r := r) (M := M) (N := N) hn target deltaEnv Benv D hBenv hD hlog
  exact measure_initializationCompactifiedActualScoreSharedEnergyBandEvent_compl_le
    hn hr target energyFloor amplitudeCap
      (Benv + target.coefficientSum + frozenResidualNormLogarithmicRadius n D)
      B A W H hdelta hdeltaSmall hamplitudeCap hB hA hW hH hlower
      (by simpa only [scheduledAdaptedChordGoodEnvironmentFailure] using hresidual)

#print axioms measure_sharedActualScoreEnergyBand_compl_le_of_goodEnvironment

end

end MMNNTrain
