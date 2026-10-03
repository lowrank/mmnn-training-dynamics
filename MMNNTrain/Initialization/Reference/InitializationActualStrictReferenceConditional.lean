import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionStrictGaussianConditional
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
Reference selection above the measurable strict spectral Gaussian split.

The strict-cutoff module already gives the complementary amplitude conditional
on the entire pair `(non-amplitude environment, strict-high amplitude)`.  A
reference selected from that pair may discard information.  Therefore an
arbitrary measurable reference does *not* automatically retain the same
conditional complement kernel: its kernel must factor through the selection,
or the selection must carry a measurable recovery of the full pair.  This
file records precisely that economical interface.  It introduces no analytic
tail, rank, or dimension assertion; any such bound is an explicit fiberwise
premise for the selected-reference kernel.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- A measurable reference extracted from the frozen non-amplitude
environment and the strict-high Gaussian amplitude.  The selector may be
vector-, field-, or scalar-valued; measurability is its only intrinsic
requirement here. -/
structure ActualStrictReferenceSelector (n r : ℕ) (R : Type*) [MeasurableSpace R] where
  toFun : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n → R
  measurable_toFun : Measurable toFun

/-- The part of the initialization exposed before selecting an adapted
reference: the non-amplitude environment together with strict-high amplitude. -/
noncomputable def initializationActualStrictEnvironmentHigh {n r : ℕ}
    (M : ℕ) (tau : ℝ) :
    (InitializationCoordinate n r → ℝ) →
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n :=
  fun z ↦
    (nonAmplitudeEnvironmentTuple n r z,
      (sourceActualCompressionStrictProjectedAmplitudePair
        (nonAmplitudeEnvironmentTuple n r z) M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst)

/-- The strict-cutoff amplitude complementary to the selected high component. -/
noncomputable def initializationActualStrictComplement {n r : ℕ}
    (M : ℕ) (tau : ℝ) :
    (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
  fun z ↦
    (sourceActualCompressionStrictProjectedAmplitudePair
      (nonAmplitudeEnvironmentTuple n r z) M tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).snd

/-- The strict reference selected from the exposed environment/high pair. -/
noncomputable def initializationActualStrictReference {n r : ℕ} {R : Type*}
    [MeasurableSpace R] (selector : ActualStrictReferenceSelector n r R)
    (M : ℕ) (tau : ℝ) : (InitializationCoordinate n r → ℝ) → R :=
  selector.toFun ∘ initializationActualStrictEnvironmentHigh M tau

private theorem measurable_initializationStandardizedAmplitudeEuclidean
    (n r : ℕ) :
    Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
    hstandardized

/-- The exposed environment/high pair is measurable in the initialization
coordinates. -/
theorem measurable_initializationActualStrictEnvironmentHigh
    (n r M : ℕ) (tau : ℝ) :
    Measurable (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) := by
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  let g : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n × InitialAmplitudeEuclideanSpace n := fun ex ↦
    sourceActualCompressionStrictProjectedAmplitudePair ex.1 M tau ex.2
  have hg : Measurable g :=
    measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau
  have hinput : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      (nonAmplitudeEnvironmentTuple n r z,
        initializationStandardizedOutputAmplitudeEuclideanVector n r z)) :=
    henvironment.prodMk (measurable_initializationStandardizedAmplitudeEuclidean n r)
  have hpair : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      g (nonAmplitudeEnvironmentTuple n r z,
        initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
    change Measurable (g ∘ fun z : InitializationCoordinate n r → ℝ ↦
      (nonAmplitudeEnvironmentTuple n r z,
        initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    exact hg.comp hinput
  exact henvironment.prodMk hpair.fst

/-- Every generic measurable strict reference is measurable at initialization. -/
theorem ActualStrictReferenceSelector.measurable_initializationActualStrictReference
    {n r : ℕ} {R : Type*} [MeasurableSpace R]
    (selector : ActualStrictReferenceSelector n r R) (M : ℕ) (tau : ℝ) :
    Measurable (initializationActualStrictReference selector M tau) :=
  selector.measurable_toFun.comp
    (measurable_initializationActualStrictEnvironmentHigh n r M tau)

/-- The known conditional kernel of the strict complement after exposing the
full environment/high pair. -/
noncomputable def initializationActualStrictEnvironmentHighComplementKernel
    (n r M : ℕ) (tau : ℝ) :
    Kernel (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)
      (InitialAmplitudeEuclideanSpace n) :=
  Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
    (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
      n r M tau).snd

/-- The complement has its explicit strict-cutoff kernel conditional on the
full environment/high pair. -/
theorem initialization_actualStrictComplement_hasCondDistrib_given_environment_high
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (tau : ℝ) :
    HasCondDistrib
      (initializationActualStrictComplement (n := n) (r := r) M tau)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau)
      (initializationActualStrictEnvironmentHighComplementKernel n r M tau)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  change HasCondDistrib
    (fun z : InitializationCoordinate n r → ℝ ↦
      (sourceActualCompressionStrictProjectedAmplitudePair
        (nonAmplitudeEnvironmentTuple n r z) M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).snd)
    (fun z : InitializationCoordinate n r → ℝ ↦
      (nonAmplitudeEnvironmentTuple n r z,
        (sourceActualCompressionStrictProjectedAmplitudePair
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst))
    (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
      (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
        n r M tau).snd)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
  exact initialization_sourceActualCompressionStrictHighComplement_hasCondDistrib_given_environment_high
    hn M tau

/-- A tail or small-ball estimate for a selected reference must be supplied
fiberwise.  Nothing in the reference-selection layer infers such a bound or
a dimension/rank margin. -/
def ActualStrictReferenceComplementFiberBound {n r : ℕ} {R : Type*}
    [MeasurableSpace R] (eta : Kernel R (InitialAmplitudeEuclideanSpace n))
    (good : Set R) (bad : Set (InitialAmplitudeEuclideanSpace n)) (charge : ℝ≥0∞) : Prop :=
  ∀ reference ∈ good, eta reference bad ≤ charge

/-- If the full environment/high complement kernel factors through a
measurable reference selector, then conditioning monotonicity transports the
literal complement law to that reference.  The factorization is essential:
for a lossy reference, the correct kernel is generally a mixture over the
unobserved environment/high information and must be supplied separately. -/
theorem initialization_actualStrictComplement_hasCondDistrib_given_reference
    {n r : ℕ} {R : Type*} [MeasurableSpace R]
    (hn : n ≠ 0) (M : ℕ) (tau : ℝ)
    (selector : ActualStrictReferenceSelector n r R)
    (eta : Kernel R (InitialAmplitudeEuclideanSpace n)) [IsSFiniteKernel eta]
    (hfactor : initializationActualStrictEnvironmentHighComplementKernel n r M tau =
      eta.comap selector.toFun selector.measurable_toFun) :
    HasCondDistrib
      (initializationActualStrictComplement (n := n) (r := r) M tau)
      (initializationActualStrictReference selector M tau)
      eta
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hfull : HasCondDistrib
      (initializationActualStrictComplement (n := n) (r := r) M tau)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau)
      (eta.comap selector.toFun selector.measurable_toFun)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    rw [← hfactor]
    exact initialization_actualStrictComplement_hasCondDistrib_given_environment_high hn M tau
  simpa only [initializationActualStrictReference, Function.comp_def] using
    HasCondDistrib.comp_right (κ := eta) (hf := selector.measurable_toFun) hfull

/-- An information-preserving selector has the required factorization for
free.  This corollary is the economical route when the chosen reference is a
measurable encoding of the entire environment/high pair rather than a lossy
summary of it. -/
theorem initialization_actualStrictComplement_hasCondDistrib_of_recoverable_reference
    {n r : ℕ} {R : Type*} [MeasurableSpace R]
    (hn : n ≠ 0) (M : ℕ) (tau : ℝ)
    (selector : ActualStrictReferenceSelector n r R)
    (recover : R → NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)
    (hrecover_measurable : Measurable recover)
    (hrecover : ∀ w, recover (selector.toFun w) = w)
    [IsSFiniteKernel (initializationActualStrictEnvironmentHighComplementKernel n r M tau)] :
    HasCondDistrib
      (initializationActualStrictComplement (n := n) (r := r) M tau)
      (initializationActualStrictReference selector M tau)
      ((initializationActualStrictEnvironmentHighComplementKernel n r M tau).comap
        recover hrecover_measurable)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  apply initialization_actualStrictComplement_hasCondDistrib_given_reference
    hn M tau selector
  ext w s hs
  change initializationActualStrictEnvironmentHighComplementKernel n r M tau w s =
    initializationActualStrictEnvironmentHighComplementKernel n r M tau
      (recover (selector.toFun w)) s
  rw [hrecover w]

end

end MMNNTrain
