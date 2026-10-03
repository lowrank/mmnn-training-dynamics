import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionStrictGaussianConditional
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationFirstKickLocalCovarianceEnergy
import MMNNTrain.Scaffold.OperatorTheory.Ridge.FiniteRankRidgeResolvent
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
The honest interface between the measurable strict amplitude split and the
literal output-feature covariance after the first population-gradient kick.

The post-kick covariance is already a concrete finite-rank `L²` operator,
but the current development has no deterministic comparison of it with a
reference depending only on the frozen environment and the strict-high
amplitude.  Nor does it have the manuscript's effective-dimension estimate.
This module records those two requirements in their exact finite-source form.

In particular, the interface does not claim that the reference exists, that
the comparison holds on a likely shell, or that its effective-dimension bound
has been proved.  Those are the remaining analytic obligations.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

noncomputable instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

noncomputable instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

/-- The literal output-feature covariance after one simultaneous
population-gradient kick.  This is the post-first-kick operator denoted by
the shell covariance in the manuscript; it is not an auxiliary reference
operator. -/
noncomputable def initializationPostFirstKickOutputFeatureCovariance
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  normalizedOutputFeatureCovariance (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      eta)

/-- The literal post-kick covariance remains positive.  This is structural
only: it supplies neither a lower ridge nor a comparison with a reference. -/
theorem initializationPostFirstKickOutputFeatureCovariance_quadratic_nonneg
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    0 ≤ inner ℝ (initializationPostFirstKickOutputFeatureCovariance target eta z f) f :=
  normalizedOutputFeatureCovariance_quadratic_nonneg _ _ _

/-- The literal post-kick covariance is self-adjoint. -/
theorem initializationPostFirstKickOutputFeatureCovariance_isSelfAdjoint
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    IsSelfAdjoint (initializationPostFirstKickOutputFeatureCovariance target eta z) :=
  normalizedOutputFeatureCovariance_isSelfAdjoint _ _

/-- The covariance formed by a finite source feature map.  It is written as
`T T†` so a Gaussian field produced from a strict-split complementary
amplitude has precisely this covariance up to the fixed variance factor. -/
noncomputable def finiteSourceFeatureCovariance
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  T.comp (ContinuousLinearMap.adjoint T)

/-- The finite-source formula for the effective dimension of `T T†` at
ridge `mu`:

`tr (T† T (T† T + mu I)⁻¹)`.

The sum uses the fixed Euclidean coordinate basis, avoiding any infinite
dimensional trace or a spectral choice.  It is definitionally the quantity
that must be bounded uniformly for the high-conditioned reference feature
map; no estimate is asserted here. -/
noncomputable def finiteSourceRidgeEffectiveDimension
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (mu : ℝ) (hmu : 0 < mu) : ℝ :=
  ∑ k : Fin n,
    inner ℝ
      (T (finiteRankGramResolvent T mu hmu
        (EuclideanSpace.basisFun (Fin n) ℝ k)))
      (T (EuclideanSpace.basisFun (Fin n) ℝ k))

/-- A reference field driven by the strict complementary amplitude after
the environment and strict-high amplitude have been exposed.  Its feature
map is intentionally supplied by the analytic argument: the existing
algebraic split alone cannot determine a post-kick reference curve. -/
noncomputable def initializationStrictHighReferenceComplementField
    {n r : ℕ} (referenceFeatureMap :
      NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
        InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure)
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  referenceFeatureMap e
    ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi)
    ((sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin xi)

/-- The source-only analytic interface needed to turn the strict conditional
Gaussian split into a post-kick spectral argument.

`shell` is intentionally explicit.  The existing first-kick algebra gives
deterministic upper envelopes only on entry-type events, so claiming the
operator comparison outside its intended shell would be false.  The reference
feature map depends on the environment and the strict-high component only;
it acts on the complementary Gaussian amplitude.  The two final fields are
exactly the missing uniform comparison and finite-source effective-dimension
bound. -/
structure InitializationPostFirstKickStrictReferenceCondition
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) (M : ℕ) (tau : ℝ)
    (mu : ℝ) (hmu : 0 < mu)
    (shell : Set (InitializationCoordinate n r → ℝ))
    (dimensionBound covarianceError : ℝ) where
  /-- The high-conditioned finite source feature map. -/
  referenceFeatureMap :
    NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure
  /-- The scalar field supplied by a fixed source vector is jointly
  measurable in the two conditioning variables.  This is the measurability
  premise needed to push the existing strict-complement conditional kernel
  through a reference-field functional. -/
  measurable_referenceFeatureMap_apply : ∀ u : InitialAmplitudeEuclideanSpace n,
    Measurable (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      referenceFeatureMap eh.1 eh.2 u)
  /-- The covariance comparison is asserted only on the stated shell. -/
  covarianceApproximation : ∀ z, z ∈ shell →
    ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
        finiteSourceFeatureCovariance
          (referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))‖ ≤
      covarianceError
  /-- The actual quantitative effective-dimension input, uniformly over the
  frozen environment and all exposed strict-high amplitudes. -/
  effectiveDimension : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
    finiteSourceRidgeEffectiveDimension (referenceFeatureMap e high) mu hmu ≤ dimensionBound

/-- The prospective post-kick reference field evaluated at an actual
initialization sample.  Its high and complementary arguments are exactly the
two measurable variables whose conditional law has already been constructed
in `InitializationActualCompressionStrictGaussianConditional`. -/
noncomputable def initializationPostFirstKickStrictReferenceComplementField
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) : Lp ℝ 2 normalizedIntervalMeasure :=
  initializationStrictHighReferenceComplementField condition.referenceFeatureMap
    (nonAmplitudeEnvironmentTuple n r z) M tau
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)

/-- Expanding the sample-level reference field exhibits the strict-high and
complementary amplitudes explicitly. -/
theorem initializationPostFirstKickStrictReferenceComplementField_apply
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickStrictReferenceComplementField condition z =
      condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        ((sourceActualCompressionStrictHighComplementMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) :=
  rfl

/-- On its declared shell, a strict-reference condition gives the exact
operator comparison between the literal first-kick covariance and the
high-conditioned reference covariance. -/
theorem InitializationPostFirstKickStrictReferenceCondition.covarianceApproximation_on
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell) :
    ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
        finiteSourceFeatureCovariance
          (condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))‖ ≤
      covarianceError :=
  condition.covarianceApproximation z hz

/-- The same condition supplies the intended effective-dimension bound for
every possible conditional fiber.  This theorem deliberately does not turn
that premise into a probability statement; a Gaussian quadratic-tail estimate
is still required after the conditional kernel is pushed through the
reference feature map. -/
theorem InitializationPostFirstKickStrictReferenceCondition.effectiveDimension_le
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    finiteSourceRidgeEffectiveDimension (condition.referenceFeatureMap e high) mu hmu ≤
      dimensionBound :=
  condition.effectiveDimension e high

/-- The strict-reference complementary field is exactly a high-conditioned
linear image of the measurable strict complement.  This exposes the input to
the existing conditional Gaussian law without asserting that the supplied
reference map has the required analytic bounds. -/
theorem initializationStrictHighReferenceComplementField_apply
    {n r : ℕ} (referenceFeatureMap :
      NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
        InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure)
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    initializationStrictHighReferenceComplementField referenceFeatureMap e M tau xi =
      referenceFeatureMap e
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi)
        ((sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin xi) :=
  rfl

end

end MMNNTrain
