import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveComplementErrorThreeWaySplit
import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionCutoffNesting
import MMNNTrain.Initialization.EntryKick.Reference.InitializationActualPostKickStrictReferenceKernel
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
The conditional-law transport for the continuous cutoff band.

At the lower cutoff `sigma^2`, expose the environment and the lower-cutoff
amplitude.  The remaining amplitude already has a conditional Gaussian law.
This file pushes that law through the difference between the reference field
at the exposed lower-cutoff amplitude and at its deterministic strict-high
part.  It deliberately asserts no covariance or tail bound: those are the
remaining analytic inputs.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

private instance : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
  infer_instance

/-- The reference-field difference caused by the continuous cutoff band.
Both the lower-cutoff amplitude and its strict-high component are read from
the conditioning variable; only the final complementary input remains random.
-/
noncomputable def initializationAdaptiveCutoffBandMiddleReferenceMap
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError) :
    ((NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n) → Lp ℝ 2 normalizedIntervalMeasure :=
  fun euv ↦ condition.referenceFeatureMap euv.1.1 euv.1.2 euv.2 -
    condition.referenceFeatureMap euv.1.1
      (Matrix.toEuclideanLin (m := Fin n) (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) euv.1.1 tau)
        euv.1.2) euv.2

/-- The cutoff-band reference difference is jointly measurable in the
lower-cutoff conditioning pair and the lower-cutoff complement. -/
theorem measurable_initializationAdaptiveCutoffBandMiddleReferenceMap
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError) :
    Measurable (initializationAdaptiveCutoffBandMiddleReferenceMap condition) := by
  unfold initializationAdaptiveCutoffBandMiddleReferenceMap
  apply Measurable.sub
  · exact condition.measurable_referenceFeatureMap_apply_complement
  · change Measurable ((fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      condition.referenceFeatureMap p.1.1 p.1.2 p.2) ∘
      (fun euv : ((NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n) ↦
        ((euv.1.1,
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (sourceActualCompressionStrictHighProjectionMatrix (M := M) euv.1.1 tau)
            euv.1.2), euv.2)))
    apply Measurable.comp
    · exact condition.measurable_referenceFeatureMap_apply_complement
    · apply Measurable.prodMk
      · apply Measurable.prodMk
        · exact measurable_fst.comp measurable_fst
        · have hhigh : Measurable (fun eu : NonAmplitudeEnvironment n r ×
            InitialAmplitudeEuclideanSpace n ↦
            Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
              (sourceActualCompressionStrictHighProjectionMatrix (M := M) eu.1 tau) eu.2) :=
            by
              have hpair : Measurable (fun eu : NonAmplitudeEnvironment n r ×
                  InitialAmplitudeEuclideanSpace n ↦
                  (sourceActualCompressionStrictHighProjectionMatrix (M := M) eu.1 tau,
                    eu.2)) :=
                ((measurable_sourceActualCompressionStrictHighProjectionMatrix
                  (n := n) (r := r) (M := M) tau).comp measurable_fst).prodMk measurable_snd
              convert Matrix.continuous_uncurry_toEuclideanCLM.measurable.comp hpair using 1 <;>
                rfl
          exact hhigh.comp measurable_fst
      · exact measurable_snd

/-- The literal cutoff-band reference field, with the lower-cutoff complement
as its sole unexposed amplitude coordinate. -/
noncomputable def initializationAdaptiveCutoffBandMiddleReferenceField
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError) (sigma : ℝ) :
    (InitializationCoordinate n r → ℝ) → Lp ℝ 2 normalizedIntervalMeasure :=
  fun z ↦ initializationAdaptiveCutoffBandMiddleReferenceMap condition
    ((nonAmplitudeEnvironmentTuple n r z,
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      sourceActualCompressionLowerCutoffComplementVector (M := M)
        (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))

/-- The conditional kernel of the cutoff-band reference field. -/
noncomputable def initializationAdaptiveCutoffBandMiddleReferenceConditionalKernel
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError) (sigma : ℝ) :
    Kernel (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)
      (Lp ℝ 2 normalizedIntervalMeasure) :=
  ((Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
    (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
      n r M sigma).snd) ⊗ₖ
    Kernel.deterministic (initializationAdaptiveCutoffBandMiddleReferenceMap condition)
      (measurable_initializationAdaptiveCutoffBandMiddleReferenceMap condition)).snd

/-- The cutoff-band reference field has the exact conditional law obtained by
transporting the existing lower-cutoff Gaussian complement kernel. -/
theorem initialization_adaptiveCutoffBandMiddleReferenceField_hasCondDistrib
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (sigma : ℝ) :
    HasCondDistrib
      (initializationAdaptiveCutoffBandMiddleReferenceField condition sigma)
      (fun z : InitializationCoordinate n r → ℝ ↦
        (nonAmplitudeEnvironmentTuple n r z,
          (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
            (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationAdaptiveCutoffBandMiddleReferenceConditionalKernel condition sigma)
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
      initializationAdaptiveCutoffBandMiddleReferenceMap condition
        ((nonAmplitudeEnvironmentTuple n r z,
            (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
              (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
          sourceActualCompressionLowerCutoffComplementVector (M := M)
            (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) _ _ _
  simpa only [initializationAdaptiveCutoffBandMiddleReferenceField,
    initializationAdaptiveCutoffBandMiddleReferenceConditionalKernel] using
    (initialization_lowerCutoffComplement_hasCondDistrib
      (n := n) (r := r) (M := M) hn M sigma).parametric_map
      (initializationAdaptiveCutoffBandMiddleReferenceMap condition)
      (measurable_initializationAdaptiveCutoffBandMiddleReferenceMap condition)

/-- Under the supplied reference identification, the conditionally transported
field is exactly the null-source summand in the lower-cutoff three-way split.
The nesting hypothesis is used only to recover the strict-high component from
the lower-cutoff amplitude. -/
theorem initializationAdaptiveCutoffBandMiddleReferenceField_eq_highSmallNull
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu sigma : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hsigma : 0 ≤ sigma) (hsigma_tau : sigma ≤ tau)
    (z : InitializationCoordinate n r → ℝ) :
    initializationAdaptiveCutoffBandMiddleReferenceField condition sigma z =
      initializationPostFirstKickHighSmallNullErrorField target eta
        (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) -
          (sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionLowerCutoffComplementVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let U : InitialAmplitudeEuclideanSpace n :=
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e (sigma ^ 2)).toEuclideanLin xi
  let H : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  let N : InitialAmplitudeEuclideanSpace n :=
    sourceActualCompressionLowerCutoffComplementVector (M := M) e (sigma ^ 2) xi
  have hhigh :
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin U = H := by
    dsimp [U, H]
    exact sourceActualCompressionStrictHighProjection_apply_sigmaCutoff_eq
      (M := M) e hsigma hsigma_tau xi
  simp only [initializationAdaptiveCutoffBandMiddleReferenceField,
    initializationAdaptiveCutoffBandMiddleReferenceMap]
  change condition.referenceFeatureMap e U N -
      condition.referenceFeatureMap e
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin U) N =
      initializationPostFirstKickHighSmallNullErrorField target eta e H (U - H) N
  rw [hreference]
  simp only [initializationPostFirstKickHighSmallNullErrorField,
    initializationPostFirstKickHighSmallFeatureMap, ContinuousLinearMap.sub_apply]
  rw [show H + (U - H) = U by abel, hhigh]

/-- Any fiberwise cutoff-band tail on a measurable lower-cutoff good event
transports to the literal initialization law.  This uses the project's
standard conditional-kernel integration lemma rather than reproving it. -/
theorem measure_initializationAdaptiveCutoffBandMiddleReferenceField_norm_ge_le_of_kernel_on
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (sigma radius : ℝ)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A) (c : ℝ≥0∞)
    (hkernel : ∀ x ∈ A,
      (initializationAdaptiveCutoffBandMiddleReferenceConditionalKernel condition sigma) x
        {f | radius ≤ ‖f‖} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | radius ≤ ‖initializationAdaptiveCutoffBandMiddleReferenceField condition sigma z‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z : InitializationCoordinate n r → ℝ ↦
          (nonAmplitudeEnvironmentTuple n r z,
            (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
              (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) Aᶜ + c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) →
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n :=
    fun z ↦ (nonAmplitudeEnvironmentTuple n r z,
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
  let Y := initializationAdaptiveCutoffBandMiddleReferenceField condition sigma
  let κ := initializationAdaptiveCutoffBandMiddleReferenceConditionalKernel condition sigma
  let _ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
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
  let _ : IsSFiniteKernel κ := by
    unfold κ initializationAdaptiveCutoffBandMiddleReferenceConditionalKernel
    infer_instance
  have hB : MeasurableSet {f : Lp ℝ 2 normalizedIntervalMeasure | radius ≤ ‖f‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_adaptiveCutoffBandMiddleReferenceField_hasCondDistrib condition hn sigma
  simpa only [Y, X, κ, μ, Set.preimage_setOf_eq] using
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hcond hA hB hkernel

end

end MMNNTrain
