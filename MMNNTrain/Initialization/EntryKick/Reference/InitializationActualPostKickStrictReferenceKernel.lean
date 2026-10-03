import MMNNTrain.Initialization.EntryKick.Output.InitializationActualPostKickStrictSplitBridge
import MMNNTrain.Initialization.Reference.InitializationActualStrictReferenceConditional
import MMNNTrain.Scaffold.Probability.Conditioning.ParametricConditionalMap
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
The conditional reference-field kernel for the actual strict amplitude split.

The post-kick strict-reference condition supplies measurability only after a
fixed Euclidean source vector is inserted.  Since the source space is finite,
expanding the complementary amplitude in its standard orthonormal basis
upgrades this to joint measurability in environment, exposed strict-high
amplitude, and complementary amplitude.  That is exactly what is needed to
push the already constructed complementary conditional kernel through the
reference feature map.

This file constructs no reference feature map and proves no effective-
dimension or quadratic-tail estimate.  Those remain explicit assumptions of
`InitializationPostFirstKickStrictReferenceCondition`.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/- A high-conditioned finite source feature map is jointly measurable after
its complementary source input is restored.  The finite Euclidean basis is
essential here: the condition supplies measurability only for fixed input
vectors, and linearity expands an arbitrary complementary input into their
finite sum. -/
namespace InitializationPostFirstKickStrictReferenceCondition

theorem measurable_referenceFeatureMap_apply_complement
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError) :
    Measurable (fun ehc :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      condition.referenceFeatureMap ehc.1.1 ehc.1.2 ehc.2) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
    infer_instance
  rw [show (fun ehc :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      condition.referenceFeatureMap ehc.1.1 ehc.1.2 ehc.2) =
      fun ehc ↦ ∑ k : Fin n, ehc.2 k •
        condition.referenceFeatureMap ehc.1.1 ehc.1.2
          (EuclideanSpace.basisFun (Fin n) ℝ k) by
        funext ehc
        nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ehc.2]
        simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr]]
  apply Finset.measurable_sum
  intro k hk
  have hcoordinate : Measurable (fun ehc :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦ ehc.2 k) :=
    (measurable_pi_apply k).comp
      ((EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable.comp measurable_snd)
  have hfeature : Measurable (fun ehc :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      condition.referenceFeatureMap ehc.1.1 ehc.1.2
        (EuclideanSpace.basisFun (Fin n) ℝ k)) :=
    (condition.measurable_referenceFeatureMap_apply
      (EuclideanSpace.basisFun (Fin n) ℝ k)).comp measurable_fst
  exact hcoordinate.smul hfeature

end InitializationPostFirstKickStrictReferenceCondition

/-- The strict-reference field evaluated at the literal initialization.  It
is a linear image of the complementary Gaussian amplitude after the full
environment/strict-high pair has been exposed. -/
noncomputable def initializationActualPostFirstKickStrictReferenceComplementField
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError) :
    (InitializationCoordinate n r → ℝ) → Lp ℝ 2 normalizedIntervalMeasure :=
  fun z ↦ condition.referenceFeatureMap
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
    (initializationActualStrictComplement (n := n) (r := r) M tau z)

/-- The conditional kernel of the high-conditioned reference field.  This is
the pushforward of the strict-complement kernel by the reference map which
also reads the conditioning pair. -/
noncomputable def initializationActualPostFirstKickStrictReferenceComplementConditionalKernel
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError) :
    Kernel (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)
      (Lp ℝ 2 normalizedIntervalMeasure) :=
  ((initializationActualStrictEnvironmentHighComplementKernel n r M tau) ⊗ₖ
    Kernel.deterministic
      (fun ehc :
        (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
          InitialAmplitudeEuclideanSpace n ↦
        condition.referenceFeatureMap ehc.1.1 ehc.1.2 ehc.2)
      condition.measurable_referenceFeatureMap_apply_complement).snd

/-- After exposing the complete environment and strict-high amplitude, the
strict-reference field has the stated pushforward conditional law.  The
reference map may depend arbitrarily on the exposed pair, but it is linear in
the remaining complementary Gaussian amplitude. -/
theorem initialization_actualPostFirstKickStrictReferenceComplementField_hasCondDistrib
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) :
    HasCondDistrib
      (initializationActualPostFirstKickStrictReferenceComplementField condition)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau)
      (initializationActualPostFirstKickStrictReferenceComplementConditionalKernel condition)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let _ : IsProbabilityMeasure
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) :=
    (initializationProbabilitySpace n r).prop
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  let _ : IsMarkovKernel
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M tau) := by
    unfold initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
    apply Kernel.IsMarkovKernel.map
    exact measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau
  let _ : IsSFiniteKernel
      (initializationActualStrictEnvironmentHighComplementKernel n r M tau) := by
    unfold initializationActualStrictEnvironmentHighComplementKernel
    infer_instance
  change HasCondDistrib
    (fun z : InitializationCoordinate n r → ℝ ↦
      condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
        (sourceActualCompressionStrictProjectedAmplitudePair
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).1
        (sourceActualCompressionStrictProjectedAmplitudePair
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).2)
    _ _ _
  simpa only [initializationActualPostFirstKickStrictReferenceComplementField,
    initializationActualPostFirstKickStrictReferenceComplementConditionalKernel,
    initializationActualStrictEnvironmentHigh, initializationActualStrictComplement] using
    (initialization_actualStrictComplement_hasCondDistrib_given_environment_high
      (r := r) hn M tau).parametric_map
        (fun ehc :
          (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
            InitialAmplitudeEuclideanSpace n ↦
          condition.referenceFeatureMap ehc.1.1 ehc.1.2 ehc.2)
        condition.measurable_referenceFeatureMap_apply_complement

end

end MMNNTrain
