import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandConditionalLaw
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction

/-!
Good-event transport for the continuous cutoff-band reference field.

The only quantitative input is a fiberwise kernel tail on a measurable set of
the exposed environment and lower-cutoff amplitude.  Its construction remains
the analytic tail obligation.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The linear cutoff-band reference map on a fixed lower-cutoff fiber. -/
noncomputable def initializationAdaptiveCutoffBandCoreLinearMap
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  condition.referenceFeatureMap x.1 x.2 -
    condition.referenceFeatureMap x.1
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M) x.1 tau).toEuclideanLin x.2)

/-- The HS good event sufficient for a cutoff-band conditional Markov tail. -/
def initializationAdaptiveCutoffBandCoreHSEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (sigma rho : ℝ) : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {x | euclideanBasisHilbertSchmidtNorm
    ((initializationAdaptiveCutoffBandCoreLinearMap condition x).comp
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma))) ≤ rho}

/-- The same HS condition in finite squared-column form.  This presentation
is the economical route for event measurability: it needs only finitely many
real-valued core-field norms. -/
def initializationAdaptiveCutoffBandCoreHSSquaredEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (sigma rho : ℝ) : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {x | ∑ k : Fin n, ‖initializationAdaptiveCutoffBandCoreMap condition
    (x, (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
      (EuclideanSpace.basisFun (Fin n) ℝ k))‖ ^ 2 ≤ rho ^ 2}

/-- A fiberwise cutoff-band tail on a measurable lower-cutoff good event
transports to the literal initialization law. -/
theorem measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_kernel_on
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (sigma radius : ℝ)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A) (c : ℝ≥0∞)
    (hkernel : ∀ x ∈ A,
      (initializationAdaptiveCutoffBandCoreConditionalKernel condition sigma) x
        {f | radius ≤ ‖f‖} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | radius ≤ ‖initializationAdaptiveCutoffBandCoreField condition sigma z‖} ≤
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
  let Y := initializationAdaptiveCutoffBandCoreField condition sigma
  let κ := initializationAdaptiveCutoffBandCoreConditionalKernel condition sigma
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
    unfold κ initializationAdaptiveCutoffBandCoreConditionalKernel
    infer_instance
  have hB : MeasurableSet {f : Lp ℝ 2 normalizedIntervalMeasure | radius ≤ ‖f‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_adaptiveCutoffBandCoreField_hasCondDistrib condition hn sigma
  simpa only [Y, X, κ, μ, Set.preimage_ofPred_eq] using
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hcond hA hB hkernel

end

end MMNNTrain
