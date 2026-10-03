import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeTailTransport
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualEnvelope
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeLiftMeasurable
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeTails

/-!
Fiberwise upper tails for compactified-chord common coefficient energy.

The deterministic coordinate cap and the affine-residual Markov envelope are
combined without an ambient-dimensional norm truncation.  This is only a
fixed-fiber upper tail; uniform environment control remains an explicit input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The coordinatewise standardized-amplitude failure event in Euclidean
amplitude space. -/
def compactifiedChordStandardizedAmplitudeCoordinateBadEvent (n : ℕ) (B : ℝ) :
    Set (InitialAmplitudeEuclideanSpace n) :=
  {xi | ∃ k : Fin n, B < |EuclideanSpace.equiv (Fin n) ℝ xi k|}

/-- The Euclidean coordinate failure event is Borel measurable. -/
theorem measurableSet_compactifiedChordStandardizedAmplitudeCoordinateBadEvent
    (n : ℕ) (B : ℝ) :
    MeasurableSet (compactifiedChordStandardizedAmplitudeCoordinateBadEvent n B) := by
  rw [show compactifiedChordStandardizedAmplitudeCoordinateBadEvent n B =
    ⋃ k : Fin n, {xi | B < |EuclideanSpace.equiv (Fin n) ℝ xi k|} by
      ext xi
      simp only [compactifiedChordStandardizedAmplitudeCoordinateBadEvent, mem_iUnion,
        Set.mem_ofPred_eq]]
  apply MeasurableSet.iUnion
  intro k
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      ((measurable_pi_apply k).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.continuous.measurable))

/-- The pushforward standardized-amplitude law has the existing finite
coordinate-union Gaussian tail. -/
theorem measure_map_compactifiedChordStandardizedAmplitudeCoordinateBadEvent_le
    (n r : ℕ) (hn : n ≠ 0) {B : ℝ} (hB : 0 ≤ B) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      (compactifiedChordStandardizedAmplitudeCoordinateBadEvent n B) ≤
      ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hamp : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
      (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hstandardized
  have hsubset :
      (initializationStandardizedOutputAmplitudeEuclideanVector n r) ⁻¹'
        compactifiedChordStandardizedAmplitudeCoordinateBadEvent n B ⊆
        initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B := by
    intro z hz
    rcases hz with ⟨k, hk⟩
    apply mem_initializationAllStandardizedOutputAmplitudeAbsTailEvent_iff n r B z |>.2
    refine ⟨k, le_of_lt ?_⟩
    change B < |initializationStandardizedOutputAmplitudeVector n r z k| at hk
    exact hk
  have htailReal :
      μ.real (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) ≤
        ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
    simpa only [μ] using initialization_allStandardizedOutputAmplitude_absTail_measure_le
      n r hn hB
  have htailFinite : μ (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) ≠ ∞ :=
    MeasureTheory.measure_ne_top _ _
  have htail : μ (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) ≤
      ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal htailFinite]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using htailReal)
  rw [Measure.map_apply hamp
    (measurableSet_compactifiedChordStandardizedAmplitudeCoordinateBadEvent n B)]
  exact (measure_mono hsubset).trans htail

/-- The strict output-bias cap read from a non-amplitude environment.  Its
complement is aligned exactly with the pre-existing closed Gaussian tail. -/
def nonAmplitudeEnvironmentOutputBiasStrictBoundEvent (n r : ℕ) (B : ℝ) :
    Set (NonAmplitudeEnvironment n r) :=
  {e | |outerWeightMatrixEnvironmentOutputBias n r
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| < B}

/-- The strict non-amplitude output-bias cap is Borel measurable. -/
theorem measurableSet_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent
    (n r : ℕ) (B : ℝ) :
    MeasurableSet (nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r B) := by
  unfold nonAmplitudeEnvironmentOutputBiasStrictBoundEvent
  apply measurableSet_lt
  · exact (continuous_abs.measurable.comp
      ((measurable_outerWeightMatrixEnvironmentOutputBias n r).comp
        ((measurable_outerWeightMatrixEnvironmentTuple n r).comp
          (measurable_nonAmplitudeEnvironmentLift n r))))
  · exact measurable_const

/-- Reading the output bias after discarding output amplitudes leaves the
raw output-bias coordinate unchanged. -/
theorem outerWeightMatrixEnvironmentOutputBias_nonAmplitudeLift_eq_raw
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))) =
      z (.outputBias : InitializationCoordinate n r) := by
  calc
    outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))) =
        outerWeightMatrixEnvironmentOutputBias n r
          (outerWeightMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentAmplitudeLift n r (nonAmplitudeEnvironmentTuple n r z)
              (initializationOutputAmplitudeVector n r z))) :=
      (frozenOutputBias_amplitudeLift_eq_nonAmplitudeLift
        (nonAmplitudeEnvironmentTuple n r z) (initializationOutputAmplitudeVector n r z)).symm
    _ = outerWeightMatrixEnvironmentOutputBias n r
          (outerWeightMatrixEnvironmentTuple n r z) := by
        rw [nonAmplitudeEnvironmentAmplitudeLift_reconstruct]
    _ = z (.outputBias : InitializationCoordinate n r) := rfl

/-- The strict environment-bias cap has the usual output-bias Gaussian tail
under the non-amplitude pushforward law. -/
theorem measure_map_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent_compl_le
    (n r : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r B)ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have htailReal : μ.real (outputBiasAbsTailEvent n r B) ≤
      2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) := by
    simpa only [μ] using initialization_outputBias_absTail_measure_le n r hB
  have htailFinite : μ (outputBiasAbsTailEvent n r B) ≠ ∞ := MeasureTheory.measure_ne_top _ _
  have htail : μ (outputBiasAbsTailEvent n r B) ≤
      ENNReal.ofReal (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal htailFinite]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using htailReal)
  rw [Measure.map_apply henvironment
    (measurableSet_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r B).compl]
  have hpreimage :
      (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        (nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r B)ᶜ =
        outputBiasAbsTailEvent n r B := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff,
      nonAmplitudeEnvironmentOutputBiasStrictBoundEvent, Set.mem_ofPred_eq,
      outputBiasAbsTailEvent, not_lt]
    rw [outerWeightMatrixEnvironmentOutputBias_nonAmplitudeLift_eq_raw]
  rw [hpreimage]
  exact htail

/-- A coordinate Gaussian tail and the affine residual Markov tail control
the fixed-fiber compactified-chord coefficient-energy upper tail. -/
theorem measure_map_compactifiedChordConditionalCoefficientEnergy_lt_le_of_sectionBound
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (e : NonAmplitudeEnvironment n r) {B sectionCap offsetCap radius : ℝ}
    (hB : 0 ≤ B) (hsectionCap : 0 ≤ sectionCap)
    (hsection : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |nonAmplitudeEnvironmentCompactifiedChordSection n r x y e t| ≤ sectionCap)
    (hoffset : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target.eval
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
      (by
        unfold nonAmplitudeEnvironmentCompactifiedChordSection
        exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)))‖ ≤
        offsetCap)
    (hradius : 0 < radius) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | B ^ 2 * (offsetCap + radius) ^ 2 <
        compactifiedChordConditionalCoefficientEnergy n r M target x y e xi} ≤
      ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / radius ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let v := nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  have hv : Continuous v := by
    unfold v nonAmplitudeEnvironmentCompactifiedChordSection
    exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
  have hsection' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |v t| ≤ sectionCap := by
    simpa only [v] using hsection
  have hoffset' : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target.eval
      v target.continuous_eval hv‖ ≤ offsetCap := by
    simpa only [v] using hoffset
  let A := compactifiedChordStandardizedAmplitudeCoordinateBadEvent n B
  let R : Set (InitialAmplitudeEuclideanSpace n) := {xi | offsetCap + radius ≤
    ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
      v target.continuous_eval hv‖}
  let U : Set (InitialAmplitudeEuclideanSpace n) := {xi |
    B ^ 2 * (offsetCap + radius) ^ 2 <
      compactifiedChordConditionalCoefficientEnergy n r M target x y e xi}
  have hsubset : U ⊆ A ∪ R := by
    intro xi hxi
    by_contra hnot
    have hnotA : xi ∉ A := fun hxiA ↦ hnot (Or.inl hxiA)
    have hnotR : xi ∉ R := fun hxiR ↦ hnot (Or.inr hxiR)
    have hcap : ∀ k, |EuclideanSpace.equiv (Fin n) ℝ xi k| ≤ B := by
      intro k
      apply le_of_not_gt
      intro hgt
      apply hnotA
      exact ⟨k, hgt⟩
    have hnorm : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        v target.continuous_eval hv‖ < offsetCap + radius := by
      apply lt_of_not_ge
      exact hnotR
    have hdet : compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤
        B ^ 2 * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          v target.continuous_eval hv‖ ^ 2 := by
      simpa only [v] using
        compactifiedChordConditionalCoefficientEnergy_le_of_standardized_cap
          hn e xi target x y hB hcap
    have hoffset_nonneg : 0 ≤ offsetCap := (norm_nonneg _).trans hoffset'
    have hsum_nonneg : 0 ≤ offsetCap + radius :=
      (add_pos_of_nonneg_of_pos hoffset_nonneg hradius).le
    have hnorm_sq : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        v target.continuous_eval hv‖ ^ 2 ≤ (offsetCap + radius) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hsum_nonneg).mpr hnorm.le
    have hupper : compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤
        B ^ 2 * (offsetCap + radius) ^ 2 :=
      hdet.trans (mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg B))
    exact (not_lt_of_ge hupper) hxi
  have hA : μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r) A ≤
      ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) := by
    simpa only [μ, A] using
      measure_map_compactifiedChordStandardizedAmplitudeCoordinateBadEvent_le n r hn hB
  have hR : μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r) R ≤
      ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / radius ^ 2) := by
    simpa only [μ, R] using
      measure_map_frozenHiddenTaylorConditionalResidualSectionL2_norm_ge_le_of_sectionBound
        hn e target.eval v target.continuous_eval hv hsectionCap hsection' hoffset' hradius
  change μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r) U ≤ _
  calc
    μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r) U ≤
        μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r) (A ∪ R) :=
      measure_mono hsubset
    _ ≤ μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r) A +
        μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r) R :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / radius ^ 2) := add_le_add hA hR

/-- The fixed-fiber upper tail transports to initialization after charging
only the complement of an environment event carrying the two uniform bounds. -/
theorem measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_of_sectionBound
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    {B sectionCap offsetCap radius : ℝ} (hB : 0 ≤ B) (hsectionCap : 0 ≤ sectionCap)
    (hsection : ∀ e ∈ E, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |nonAmplitudeEnvironmentCompactifiedChordSection n r x y e t| ≤ sectionCap)
    (hoffset : ∀ e ∈ E,
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (by
          unfold nonAmplitudeEnvironmentCompactifiedChordSection
          exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)))‖ ≤
          offsetCap)
    (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | B ^ 2 * (offsetCap + radius) ^ 2 <
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / radius ^ 2) := by
  have htail := measure_initializationCommonSectionEnergy_compactifiedChord_lt_of_on
    (M := M) (u := B ^ 2 * (offsetCap + radius) ^ 2)
      (c := ENNReal.ofReal (∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / radius ^ 2))
      hn target x y E hE (fun e he ↦
        measure_map_compactifiedChordConditionalCoefficientEnergy_lt_le_of_sectionBound
          hn target x y e hB hsectionCap (hsection e he) (hoffset e he) hradius)
  simpa only [add_assoc] using htail

/-- The compactified-chord common energy has an unconditional explicit upper
tail: unit-frequency support costs zero and the residual offset costs only the
raw output-bias Gaussian tail. -/
theorem measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    {amplitudeCap biasCap radius : ℝ}
    (hamplitudeCap : 0 ≤ amplitudeCap) (hbiasCap : 0 ≤ biasCap)
    (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2 <
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)} ≤
      ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F := nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r
  let G := nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r biasCap
  let E := F ∩ G
  have hE : MeasurableSet E := by
    exact (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r).inter
      (measurableSet_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r biasCap)
  have hsection : ∀ e ∈ E, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |nonAmplitudeEnvironmentCompactifiedChordSection n r x y e t| ≤ 1 := by
    intro e he t _
    exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
      hn e he.1 x y t
  have hoffset : ∀ e ∈ E,
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (by
          unfold nonAmplitudeEnvironmentCompactifiedChordSection
          exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)))‖ ≤
          biasCap + target.coefficientSum := by
    intro e he
    have hbias : |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤
        biasCap := le_of_lt he.2
    have htarget : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |target.eval s| ≤ target.coefficientSum := by
      intro s _
      simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
        target.norm_eval_le_coefficient_sum s
    simpa only [mul_one] using norm_frozenHiddenTaylorConditionalResidualSectionL2_zero_le_of_bounds
      (M := M) e target.eval (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      target.continuous_eval
      (by
        unfold nonAmplitudeEnvironmentCompactifiedChordSection
        exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)))
      hbiasCap target.coefficientSum_nonneg (by norm_num) hbias htarget
      (fun s hs ↦ hsection e he s hs)
  have hconditional :=
    measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_of_sectionBound
      (M := M) (B := amplitudeCap) (sectionCap := 1)
      (offsetCap := biasCap + target.coefficientSum) (radius := radius)
      hn target x y E hE hamplitudeCap (by norm_num) hsection hoffset hradius
  have hEcomp : μ.map (nonAmplitudeEnvironmentTuple n r) Eᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
    change μ.map (nonAmplitudeEnvironmentTuple n r) (F ∩ G)ᶜ ≤ _
    have hFzero : μ.map (nonAmplitudeEnvironmentTuple n r) Fᶜ = 0 := by
      change μ.map (nonAmplitudeEnvironmentTuple n r)
        (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)ᶜ = 0
      exact measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero n r
    have hGtail : μ.map (nonAmplitudeEnvironmentTuple n r) Gᶜ ≤
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
      change μ.map (nonAmplitudeEnvironmentTuple n r)
        (nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r biasCap)ᶜ ≤ _
      exact measure_map_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent_compl_le n r hbiasCap
    rw [compl_inter]
    calc
      μ.map (nonAmplitudeEnvironmentTuple n r) (Fᶜ ∪ Gᶜ) ≤
          μ.map (nonAmplitudeEnvironmentTuple n r) Fᶜ +
            μ.map (nonAmplitudeEnvironmentTuple n r) Gᶜ := measure_union_le _ _
      _ = 0 + μ.map (nonAmplitudeEnvironmentTuple n r) Gᶜ := by
        rw [hFzero]
      _ ≤ ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
          (2 * (trainableVariance n : ℝ)))) := by
        simpa only [zero_add] using hGtail
  have hconditional' :
      μ {z | amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2 <
        initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)} ≤
        μ.map (nonAmplitudeEnvironmentTuple n r) Eᶜ +
          ENNReal.ofReal (∑ _k : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2) := by
    simpa only [μ, one_pow, mul_one] using hconditional
  exact hconditional'.trans
    (add_le_add_left
      (add_le_add_left hEcomp
        (ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))))))
      (ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)))

end

end MMNNTrain
