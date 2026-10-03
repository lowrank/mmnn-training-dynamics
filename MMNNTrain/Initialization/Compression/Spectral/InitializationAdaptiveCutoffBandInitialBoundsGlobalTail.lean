import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandInitialBoundsEvent
import MMNNTrain.Initialization.Reference.InitializationActualStrictReferenceConditional
import MMNNTrain.Initialization.Compression.Spectral.InitializationLowerCutoffAmplitudeTail

/-!
Raw probability ledger for the scalar cutoff-band initial bounds.

The conditional cutoff-band estimate uses a lower-cutoff amplitude radius, a
strict-high source radius, and a residual-offset radius.  Each of these is
already controlled by a raw initialization tail.  This file transports those
three controls to the exposed lower-cutoff law and joins them into one finite
failure ledger.  In particular, no new conditional analytic estimate is
introduced here.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The exposed lower-cutoff radius failure has the contractive Gaussian
quadratic tail of the raw standardized amplitude. -/
theorem measureReal_map_initializationAdaptiveCutoffBandLowerRadiusBoundEvent_compl_le
    {n r M : ℕ} (hn : n ≠ 0) (sigma : ℝ) {radius : ℝ} (hradius : 0 < radius) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
      (initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r radius)ᶜ ≤
      (1 / 3 : ℝ) * (Real.sqrt (n : ℝ)) ^ 2 / radius ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
  let E := initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r radius
  have hE : MeasurableSet E :=
    measurableSet_initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r radius
  have hX : Measurable X := measurable_initializationActualStrictEnvironmentHigh n r M sigma
  have hsubset : X ⁻¹' Eᶜ ⊆ {z | radius ≤
      ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} := by
    intro z hz
    change ¬ ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ radius at hz
    exact (lt_of_not_ge hz).le
  calc
    (μ.map X).real Eᶜ = μ.real (X ⁻¹' Eᶜ) := by
      change (μ.map X Eᶜ).toReal = (μ (X ⁻¹' Eᶜ)).toReal
      rw [Measure.map_apply hX hE.compl]
    _ ≤ μ.real {z | radius ≤
        ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} :=
      measureReal_mono hsubset
    _ ≤ (1 / 3 : ℝ) * (Real.sqrt (n : ℝ)) ^ 2 / radius ^ 2 :=
      measureReal_norm_initializationLowerCutoffAmplitude_ge_le hn sigma hradius

/-- The strict-high source failure of the lower-cutoff exposure is contained
in the literal raw strict-high source tail, whenever the two cutoffs nest. -/
theorem measureReal_map_initializationAdaptiveCutoffBandStrictHighSourceBoundEvent_compl_le_raw
    {n r M : ℕ} (sigma tau radius : ℝ) (hcutoff : sigma ^ 2 ≤ tau ^ 2) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
      (initializationAdaptiveCutoffBandStrictHighSourceBoundEvent n r M tau radius)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖} := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
  let E := initializationAdaptiveCutoffBandStrictHighSourceBoundEvent n r M tau radius
  have hE : MeasurableSet E :=
    measurableSet_initializationAdaptiveCutoffBandStrictHighSourceBoundEvent n r M tau radius
  have hX : Measurable X := measurable_initializationActualStrictEnvironmentHigh n r M sigma
  have hsubset : X ⁻¹' Eᶜ ⊆ {z | radius ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖} := by
    intro z hz
    change ¬ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))‖ ≤ radius at hz
    rw [sourceActualCompressionStrictHighProjection_apply_lowerCutoffProjection_eq
      (M := M) (nonAmplitudeEnvironmentTuple n r z) hcutoff] at hz
    change radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖
    rw [initializationActualStrictEnvironmentHigh,
      sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin]
    exact (lt_of_not_ge hz).le
  calc
    (μ.map X).real Eᶜ = μ.real (X ⁻¹' Eᶜ) := by
      change (μ.map X Eᶜ).toReal = (μ (X ⁻¹' Eᶜ)).toReal
      rw [Measure.map_apply hX hE.compl]
    _ ≤ μ.real {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖} :=
      measureReal_mono hsubset

/-- The amplitude-free residual failure of the exposed lower-cutoff law is
charged by the raw output-bias tail. -/
theorem measureReal_map_initializationAdaptiveCutoffBandResidualBoundEvent_compl_le_outputBiasTail
    {n r M : ℕ} (sigma : ℝ) (target : ℝ → ℝ) (htarget : Continuous target) (B : ℝ) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
      (initializationAdaptiveCutoffBandResidualBoundEvent n r target htarget
        (B + ‖continuousTargetL2 target htarget‖))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (outputBiasAbsTailEvent n r B) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
  let E := initializationAdaptiveCutoffBandResidualBoundEvent n r target htarget
    (B + ‖continuousTargetL2 target htarget‖)
  have hE : MeasurableSet E :=
    measurableSet_initializationAdaptiveCutoffBandResidualBoundEvent n r target htarget
      (B + ‖continuousTargetL2 target htarget‖)
  have hX : Measurable X := measurable_initializationActualStrictEnvironmentHigh n r M sigma
  have hsubset : X ⁻¹' Eᶜ ⊆ outputBiasAbsTailEvent n r B := by
    intro z hz
    by_contra htail
    change ¬ B ≤ |z (.outputBias : InitializationCoordinate n r)| at htail
    have hB : |initialOutputBiasFromEnvironment (nonAmplitudeEnvironmentTuple n r z)| ≤ B := by
      rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple,
        decodeInitialization_outputBias]
      exact (lt_of_not_ge htail).le
    apply hz
    change ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target htarget‖ ≤
      B + ‖continuousTargetL2 target htarget‖
    exact norm_initialResidualOffsetL2_le_of_abs_bias_le
      (nonAmplitudeEnvironmentTuple n r z) target htarget hB
  calc
    (μ.map X).real Eᶜ = μ.real (X ⁻¹' Eᶜ) := by
      change (μ.map X Eᶜ).toReal = (μ (X ⁻¹' Eᶜ)).toReal
      rw [Measure.map_apply hX hE.compl]
    _ ≤ μ.real (outputBiasAbsTailEvent n r B) := measureReal_mono hsubset

/-- The three scalar cutoff-band conditions have a raw failure ledger.  The
strict-high term is written literally, so a later source-tail estimate can be
substituted without changing the exposure transport proved here. -/
theorem measureReal_map_initializationAdaptiveCutoffBandInitialBoundsEvent_compl_le_rawHigh
    {n r M : ℕ} (hn : n ≠ 0) (sigma tau lowerRadius fullRadius complementRadius B : ℝ)
    (hlowerRadius : 0 < lowerRadius) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
      (initializationAdaptiveCutoffBandInitialBoundsEvent n r M target htarget tau lowerRadius
        (fullRadius + complementRadius) (B + ‖continuousTargetL2 target htarget‖))ᶜ ≤
      (1 / 3 : ℝ) * (Real.sqrt (n : ℝ)) ^ 2 / lowerRadius ^ 2 +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | fullRadius + complementRadius ≤
            ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖} +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outputBiasAbsTailEvent n r B) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
  let L := initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r lowerRadius
  let H := initializationAdaptiveCutoffBandStrictHighSourceBoundEvent n r M tau
    (fullRadius + complementRadius)
  let R := initializationAdaptiveCutoffBandResidualBoundEvent n r target htarget
    (B + ‖continuousTargetL2 target htarget‖)
  have hcover : (L ∩ H ∩ R)ᶜ ⊆ (Lᶜ ∪ Hᶜ) ∪ Rᶜ := by
    intro x hx
    by_cases hL : x ∈ L
    · by_cases hH : x ∈ H
      · by_cases hR : x ∈ R
        · exact False.elim (hx ⟨⟨hL, hH⟩, hR⟩)
        · exact Or.inr hR
      · exact Or.inl (Or.inr hH)
    · exact Or.inl (Or.inl hL)
  calc
    (μ.map X).real (L ∩ H ∩ R)ᶜ ≤ (μ.map X).real ((Lᶜ ∪ Hᶜ) ∪ Rᶜ) :=
      measureReal_mono hcover
    _ ≤ ((μ.map X).real Lᶜ + (μ.map X).real Hᶜ) + (μ.map X).real Rᶜ := by
      calc
        (μ.map X).real ((Lᶜ ∪ Hᶜ) ∪ Rᶜ) ≤
            (μ.map X).real (Lᶜ ∪ Hᶜ) + (μ.map X).real Rᶜ :=
          measureReal_union_le _ _
        _ ≤ ((μ.map X).real Lᶜ + (μ.map X).real Hᶜ) + (μ.map X).real Rᶜ :=
          add_le_add_left (measureReal_union_le _ _) _
    _ ≤ ((1 / 3 : ℝ) * (Real.sqrt (n : ℝ)) ^ 2 / lowerRadius ^ 2 +
        μ.real {z | fullRadius + complementRadius ≤
          ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖}) +
          μ.real (outputBiasAbsTailEvent n r B) := by
      gcongr
      · exact measureReal_map_initializationAdaptiveCutoffBandLowerRadiusBoundEvent_compl_le
          hn sigma hlowerRadius
      · exact
          measureReal_map_initializationAdaptiveCutoffBandStrictHighSourceBoundEvent_compl_le_raw
          sigma tau (fullRadius + complementRadius) hcutoff
      · exact
          measureReal_map_initializationAdaptiveCutoffBandResidualBoundEvent_compl_le_outputBiasTail
            sigma target htarget B

end

end MMNNTrain
