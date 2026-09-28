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

/-- The shared energy band supplies the environment-dependent normal-volume
chart for a fixed compactified chord. The localized full-covariance transfer
then bounds the literal score small ball, paying only the shared-band
complement and the five-dimensional Gaussian volume. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_sharedEnergyBand
    {n r M : ℕ} (hn : n ≠ 0) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial) (p : CompactifiedChordEndpoint)
    (B A W H energyFloor amplitudeCap residualCap : ℝ)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (henergyFloor : 0 ≤ energyFloor) (hamplitudeCap : 0 ≤ amplitudeCap)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 20 * (r : ℝ))
    (hB : 0 ≤ B)
    {sharedFailure : ℝ≥0∞}
    (hsharedComplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
          energyFloor amplitudeCap residualCap B A W H
            (factorialCauchyAllOrderCalibrationAmplitude r delta))ᶜ ≤ sharedFailure)
    {sigma t : ℝ} (ht : 0 ≤ t)
    (hsigmaSq : sigma ^ 2 ≤
      (((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ)) /
        (1 + 5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * residualCap ^ 2)) ^ 4)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
      sharedFailure +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
                (B + target.coefficientSum) 1)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let L := factorialCauchyAllOrderCalibrationAmplitude r delta
  let good := initializationCompactifiedActualScoreSharedEnergyBandEvent
    n r M target energyFloor amplitudeCap residualCap B A W H L
  let v := outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
    n r 5 p.1.1 p.1.2
  let R := B + target.coefficientSum
  let d := ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ)
  let T := 1 + 5 * (outerWeightVariance r : ℝ) * (amplitudeCap ^ 2 * residualCap ^ 2)
  let ε := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r M A L W H R 1
  let E := fun k ↦
    initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
      n r M target.eval v k d T
  have hr : r ≠ 0 := by omega
  have hL : 1 ≤ L := one_le_factorialCauchyAllOrderCalibrationAmplitude hr hdelta hdeltaSmall
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg hB target.coefficientSum_nonneg
  have hT : 0 < T := by
    dsimp only [T]
    have hv : 0 ≤ (outerWeightVariance r : ℝ) := by positivity
    positivity
  have hvcont : ∀ e j, Continuous (v e j) := by
    intro e j
    exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
      n r 5 p.1.1 p.1.2 e j
  have hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2) := by
    intro j
    exact measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
      n r 5 p.1.1 p.1.2 j
  have hsection : ∀ z ∈ good, ∀ j : Fin 5, ∀ u ∈ Icc (-1 : ℝ) 1,
      |v (outerWeightMatrixEnvironmentTuple n r z) j u| ≤ 1 := by
    intro z hz j u _
    have hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1 := by
      apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
      apply basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      exact fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz.2.2.2.2.1
    simp only [v, outerWeightMatrixEnvironmentCompactifiedChordSectionFamily]
    rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply p.1.1 p.1.2 z]
    exact abs_innerKernelCompactifiedChord_le_one (decodeInitialization z).1
      (Nat.pos_of_ne_zero hn) hfrequency p.1.1 p.1.2 u
  have hresidual : ∀ z ∈ good, ∀ u ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target.eval u| ≤ R := by
    intro z hz u hu
    exact fullEntryEvent_abs_initialResidualOffset_le_target_envelope B A W H z
      hz.2.2.2.2.1 target.eval
      (fun s ↦ by
        simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
          target.norm_eval_le_coefficient_sum s) u
  have hperturb : ∀ z ∈ good, ∀ k i,
      |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target.eval v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target.eval v
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤ ε := by
    intro z hz k i
    have hscaled : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
        n r B A W H L := hz.2.2.2.2
    simpa only [ε, R, v, initializationEnvironmentDependentActualHiddenKickScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
      initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple] using
      (abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_scaledFactorialCandidate_le
        B A W H (B + target.coefficientSum) 1 hL hcenter hW hR hscaled M target.eval v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
        target.continuous_eval hvcont (hresidual z hz) (hsection z hz) i).trans
        (fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
          B A W H (B + target.coefficientSum) 1 hA hW hH hR (by norm_num) hL z
          hscaled.1 M)
  have hE : ∀ k, MeasurableSet (E k) := by
    intro k
    exact measurableSet_initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
      n r M v target.continuous_eval hvmeas k d T
  have hEsub : ∀ k, E k ⊆
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
        n r M (1 / 32) k := by
    intro k
    exact initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart_subset
      n r M target.eval v k d T
  have hEdisjoint : ∀ ⦃k l⦄, k ≠ l → Disjoint (E k) (E l) := by
    intro k l hkl
    exact pairwiseDisjoint_initializationEnvironmentDependentFrozenCandidateNormalVolumeCovarianceChart
      n r M target.eval v d T hkl
  have hcertificate : ∀ k,
      HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
        n r M target.eval v target.continuous_eval hvmeas
        (outerWeightNormalCoordinateTuple r
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k))
        sigma (E k) := by
    intro k
    exact hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_normalVolumeCovarianceChart
      n r M v target.continuous_eval hvmeas k hT hsigmaSq
  have hchart : ∀ z ∈ good, z ∉ (∅ : Set (InitializationCoordinate n r → ℝ)) → ∃ k,
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E k := by
    intro z hz _
    obtain ⟨k, hmem, _, _⟩ :=
      exists_initializationFrozenCandidateNormalVolumeCovarianceChart_of_sharedEnergyBounds
        hn hrank target p z henergyFloor hamplitudeCap
        (fun q ↦ by simpa only [adaptiveCompactifiedCandidateExposedPair] using hz.1 q)
        hz.2.1 hz.2.2.1 hz.2.2.2.1
    refine ⟨k, ?_⟩
    simpa only [E, d, T, adaptiveCompactifiedCandidateExposedPair] using hmem
  have hbox :
      μ (initializationEnvironmentDependentActualNormalVolumeAtlasSmallBoxEvent
        n r M target.eval v t) ≤
        μ goodᶜ +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + ε)))) ^ 5 := by
    simpa only [good, ε, add_sub_cancel_right, measure_empty, add_zero] using
      measure_envActual_normalVolumeAtlasBox_le_of_covariance_cover_core
        v target.continuous_eval hvcont hvmeas good ε sigma (t + ε) hperturb
        E hE hEsub hEdisjoint hcertificate (∅ : Set (InitializationCoordinate n r → ℝ))
        hchart (by simpa only [ε] using hthreshold) hsigma
  have hscoreBox :
      μ {z | ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
        μ goodᶜ +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + ε)))) ^ 5 := by
    exact measure_sum_sq_le_of_envActual_normalVolumeAtlasBox target.eval v
      (fun z i ↦ initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 i)
      (by
        intro z a i
        exact initializationEnvironmentDependentActualScore_eq_compactifiedChordScore
          target.eval p.1.1 p.1.2 a z i)
      ht hbox
  have hgood : μ goodᶜ ≤ sharedFailure := by
    simpa only [μ, good, L] using hsharedComplement
  calc
    μ {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤ μ goodᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + ε)))) ^ 5 := hscoreBox
    _ ≤ sharedFailure +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + ε)))) ^ 5 := by
      exact add_le_add hgood le_rfl

#print axioms measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_sharedEnergyBand

/-- Tail-input form of the preceding estimate. The shared-band complement is
expanded into the continuum energy, amplitude, residual, and calibrated
factorial charges already used elsewhere in the initialization ledger. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_sharedEnergyBand_tails
    {n r M : ℕ} (hn : n ≠ 0) (hrank : 2 * (M + 3) < r)
    (target : RealTrigPolynomial) (p : CompactifiedChordEndpoint)
    (B A W H energyFloor amplitudeCap residualCap : ℝ)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (henergyFloor : 0 ≤ energyFloor) (hamplitudeCap : 0 ≤ amplitudeCap)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 20 * (r : ℝ))
    {lowerCharge residualCharge : ℝ≥0∞}
    (hlower :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ q : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target q.1.1 q.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ energyFloor} ≤
      lowerCharge)
    (hresidual :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | residualCap < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖} ≤ residualCharge)
    {sigma t : ℝ} (ht : 0 ≤ t)
    (hsigmaSq : sigma ^ 2 ≤
      (((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ)) /
        (1 + 5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * residualCap ^ 2)) ^ 4)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ≤
      lowerCharge +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) + residualCharge +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
              n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
                (B + target.coefficientSum) 1)))) ^ 5 := by
  have hr : r ≠ 0 := by omega
  have hsharedComplement := measure_initializationCompactifiedActualScoreSharedEnergyBandEvent_compl_le
    hn hr target energyFloor amplitudeCap residualCap B A W H hdelta hdeltaSmall
      hamplitudeCap hB hA hW hH hlower hresidual
  simpa only [add_assoc] using
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_sharedEnergyBand
      hn hrank target p B A W H energyFloor amplitudeCap residualCap hcenter hA hW hH
      henergyFloor hamplitudeCap hdelta hdeltaSmall hB hsharedComplement
      ht hsigmaSq hthreshold hsigma

#print axioms measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_sharedEnergyBand_tails

end

end MMNNTrain
