import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionCutoffNesting
import MMNNTrain.Initialization.EntryKick.Reference.InitializationActualPostKickStrictReferenceKernel

/-!
The conditional-law core for the continuous cutoff band.

At the lower cutoff `sigma^2`, expose the environment and lower-cutoff
amplitude.  The residual amplitude has an existing conditional Gaussian law;
this file transports it through the reference-field band difference.  No
fiberwise covariance or tail estimate is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The reference-field difference caused by the continuous cutoff band. -/
noncomputable def initializationAdaptiveCutoffBandCoreMap
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError) :
    ((NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n) → Lp ℝ 2 normalizedIntervalMeasure :=
  fun euv ↦ condition.referenceFeatureMap euv.1.1 euv.1.2 euv.2 -
    condition.referenceFeatureMap euv.1.1
      (sourceActualCompressionStrictProjectedAmplitudePair euv.1.1 M tau euv.1.2).fst euv.2

/-- The cutoff-band reference difference is jointly measurable. -/
theorem measurable_initializationAdaptiveCutoffBandCoreMap
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError) :
    Measurable (initializationAdaptiveCutoffBandCoreMap condition) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
    infer_instance
  unfold initializationAdaptiveCutoffBandCoreMap
  apply Measurable.sub
  · exact condition.measurable_referenceFeatureMap_apply_complement
  · change Measurable ((fun ehc :
        (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
          InitialAmplitudeEuclideanSpace n ↦
        condition.referenceFeatureMap ehc.1.1 ehc.1.2 ehc.2) ∘ fun euv :
          (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
            InitialAmplitudeEuclideanSpace n ↦
          ((euv.1.1,
            (sourceActualCompressionStrictProjectedAmplitudePair euv.1.1 M tau euv.1.2).fst),
            euv.2))
    refine condition.measurable_referenceFeatureMap_apply_complement.comp ?_
    apply Measurable.prodMk
    · apply Measurable.prodMk
      · exact measurable_fst.comp measurable_fst
      · exact measurable_fst.comp
          ((measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau).comp
            measurable_fst)
    · exact measurable_snd

/-- The lower-cutoff complement, kept in the conditional-law core so it does
not depend on the three-way error ledger. -/
noncomputable def initializationAdaptiveCutoffBandCoreLowerComplement
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) : InitialAmplitudeEuclideanSpace n :=
  (1 - sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
    (M := M) e a).toEuclideanLin x

/-- The lower-cutoff complement has the already constructed strict-cutoff
conditional Gaussian law. -/
theorem initialization_adaptiveCutoffBandCoreLowerComplement_hasCondDistrib
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (sigma : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        initializationAdaptiveCutoffBandCoreLowerComplement (M := M)
          (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (fun z : InitializationCoordinate n r → ℝ ↦
        (nonAmplitudeEnvironmentTuple n r z,
          (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
            (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
          n r M sigma).snd)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  simpa only [initializationAdaptiveCutoffBandCoreLowerComplement,
    sourceActualCompressionStrictHighComplementMatrix,
    sourceActualCompressionStrictHighProjectionMatrix,
    sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin] using
    initialization_sourceActualCompressionStrictHighComplement_hasCondDistrib_given_environment_high
      hn M sigma

/-- The literal cutoff-band reference field with the lower-cutoff complement
as its sole unexposed amplitude coordinate. -/
noncomputable def initializationAdaptiveCutoffBandCoreField
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError) (sigma : ℝ) :
    (InitializationCoordinate n r → ℝ) → Lp ℝ 2 normalizedIntervalMeasure :=
  fun z ↦ initializationAdaptiveCutoffBandCoreMap condition
    ((nonAmplitudeEnvironmentTuple n r z,
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      initializationAdaptiveCutoffBandCoreLowerComplement (M := M)
        (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))

/-- The conditional kernel of the cutoff-band reference field. -/
noncomputable def initializationAdaptiveCutoffBandCoreConditionalKernel
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError) (sigma : ℝ) :
    Kernel (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)
      (Lp ℝ 2 normalizedIntervalMeasure) :=
  ((Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
    (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
      n r M sigma).snd) ⊗ₖ
    Kernel.deterministic (initializationAdaptiveCutoffBandCoreMap condition)
      (measurable_initializationAdaptiveCutoffBandCoreMap condition)).snd

/-- The cutoff-band reference field has the transported lower-cutoff
conditional law. -/
theorem initialization_adaptiveCutoffBandCoreField_hasCondDistrib
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (sigma : ℝ) :
    HasCondDistrib
      (initializationAdaptiveCutoffBandCoreField condition sigma)
      (fun z : InitializationCoordinate n r → ℝ ↦
        (nonAmplitudeEnvironmentTuple n r z,
          (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
            (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationAdaptiveCutoffBandCoreConditionalKernel condition sigma)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let _ : IsProbabilityMeasure
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) :=
    (initializationProbabilitySpace n r).prop
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M sigma) := by
    unfold initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    apply Kernel.IsMarkovKernel.map
    exact measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M sigma
  let _ : IsSFiniteKernel
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
          n r M sigma).snd) := by
    infer_instance
  change HasCondDistrib
    (fun z : InitializationCoordinate n r → ℝ ↦
      initializationAdaptiveCutoffBandCoreMap condition
        ((nonAmplitudeEnvironmentTuple n r z,
            (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
              (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
          initializationAdaptiveCutoffBandCoreLowerComplement (M := M)
            (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) _ _ _
  simpa only [initializationAdaptiveCutoffBandCoreField,
    initializationAdaptiveCutoffBandCoreConditionalKernel,
    initializationAdaptiveCutoffBandCoreLowerComplement] using
    (initialization_adaptiveCutoffBandCoreLowerComplement_hasCondDistrib hn M sigma).parametric_map
      (initializationAdaptiveCutoffBandCoreMap condition)
      (measurable_initializationAdaptiveCutoffBandCoreMap condition)

end

end MMNNTrain
