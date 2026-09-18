import MMNNTrain.InitializationActualPostKickStrictSplitBridge
import MMNNTrain.InitializationActualStrictReferenceConditional
import MMNNTrain.ParametricConditionalMap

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

noncomputable section

/-- A high-conditioned finite source feature map is jointly measurable after
its complementary source input is restored.  The finite Euclidean basis is
essential here: the condition supplies measurability only for fixed input
vectors, and linearity expands an arbitrary complementary input into their
finite sum. -/
namespace InitializationPostFirstKickStrictReferenceCondition

theorem measurable_referenceFeatureMap_apply_complement
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError) :
    Measurable (fun ehc :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      condition.referenceFeatureMap ehc.1.1 ehc.1.2 ehc.2) := by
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
  exact (((measurable_pi_apply k).comp measurable_snd).smul
    ((condition.measurable_referenceFeatureMap_apply
      (EuclideanSpace.basisFun (Fin n) ℝ k)).comp measurable_fst))

end InitializationPostFirstKickStrictReferenceCondition

/-- The strict-reference field evaluated at the literal initialization.  It
is a linear image of the complementary Gaussian amplitude after the full
environment/strict-high pair has been exposed. -/
noncomputable def initializationActualPostFirstKickStrictReferenceComplementField
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError) :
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
      target eta M tau mu hmu shell dimensionBound covarianceError) :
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
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) :
    HasCondDistrib
      (initializationActualPostFirstKickStrictReferenceComplementField condition)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau)
      (initializationActualPostFirstKickStrictReferenceComplementConditionalKernel condition)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  simpa only [initializationActualPostFirstKickStrictReferenceComplementField,
    initializationActualPostFirstKickStrictReferenceComplementConditionalKernel] using
    (initialization_actualStrictComplement_hasCondDistrib_given_environment_high hn M tau)
      .parametric_map
        (fun ehc :
          (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
            InitialAmplitudeEuclideanSpace n ↦
          condition.referenceFeatureMap ehc.1.1 ehc.1.2 ehc.2)
        condition.measurable_referenceFeatureMap_apply_complement

end

end MMNNTrain
