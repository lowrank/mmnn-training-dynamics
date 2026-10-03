import MMNNTrain.Initialization.SourceOutput.InitializationSourceAmplitudeGaussianCovariance
import MMNNTrain.Model.Operators.InnerKernelRegularity

/-!
Point and chord test-section postcompositions of the source amplitude field.

The postcompositions here are literal continuous linear maps on the existing
output/hidden-response `L²` field.  They supply the point/chord indexing
needed by a future phase-conditioned Gaussian surrogate.  They do not identify
the postcomposed Gaussian field with the nonlinear exact first-kick score.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The normalized `L²` point section of the finite inner kernel. -/
def initialHiddenKickPointSectionL2 {n r : ℕ} (fixed : FixedParameters n r) (x : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (show MemLp (fun y ↦ innerKernel fixed x y) 2 normalizedIntervalMeasure by
    rw [memLp_two_iff_integrable_sq
      (continuous_innerKernel_right fixed x).aestronglyMeasurable]
    rw [normalizedIntervalMeasure]
    exact ((continuous_innerKernel_right fixed x).pow 2).integrableOn_Icc.smul_measure
      (by norm_num)).toLp (fun y ↦ innerKernel fixed x y)

/-- The literal `L²` chord section is the difference of its two point sections. -/
def initialHiddenKickChordSectionL2 {n r : ℕ} (fixed : FixedParameters n r) (x y : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  initialHiddenKickPointSectionL2 fixed x - initialHiddenKickPointSectionL2 fixed y

/-- Pair one hidden-response component of the source field against one fixed
source section.  This scalar map has the Hilbert codomain needed by the
existing Gaussian covariance API. -/
def sourceAmplitudeHiddenResponseSectionPostcompose {r : ℕ} (i : Fin r)
    (v : Lp ℝ 2 normalizedIntervalMeasure) :
    InitialAmplitudeL2HilbertField r →L[ℝ] ℝ :=
  (innerSL ℝ v).comp
    (PiLp.proj 2 (fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) (some i))

/-- Assemble all scalar hidden-response pairings into their Euclidean Hilbert target. -/
noncomputable def sourceAmplitudeHiddenResponseSectionEuclideanPostcompose {r : ℕ}
    (v : Lp ℝ 2 normalizedIntervalMeasure) :
    InitialAmplitudeL2HilbertField r →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ sourceAmplitudeHiddenResponseSectionPostcompose i v)

/-- The point-section postcomposition of the hidden-response source field. -/
def initialHiddenKickPointSourcePostcompose {n r : ℕ} (fixed : FixedParameters n r)
    (x : ℝ) (i : Fin r) : InitialAmplitudeL2HilbertField r →L[ℝ] ℝ :=
  sourceAmplitudeHiddenResponseSectionPostcompose i (initialHiddenKickPointSectionL2 fixed x)

/-- The chord-section postcomposition of the hidden-response source field. -/
def initialHiddenKickChordSourcePostcompose {n r : ℕ} (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) : InitialAmplitudeL2HilbertField r →L[ℝ] ℝ :=
  sourceAmplitudeHiddenResponseSectionPostcompose i (initialHiddenKickChordSectionL2 fixed x y)

/-- The Euclidean point-section postcomposition of the hidden-response source field. -/
noncomputable def initialHiddenKickPointSourceEuclideanPostcompose {n r : ℕ}
    (fixed : FixedParameters n r) (x : ℝ) :
    InitialAmplitudeL2HilbertField r →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (initialHiddenKickPointSectionL2 fixed x)

/-- The Euclidean chord-section postcomposition of the hidden-response source field. -/
noncomputable def initialHiddenKickChordSourceEuclideanPostcompose {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) :
    InitialAmplitudeL2HilbertField r →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
    (initialHiddenKickChordSectionL2 fixed x y)

/-- A source-section postcomposition applied to a component is precisely its `L²` pairing. -/
theorem sourceAmplitudeHiddenResponseSectionPostcompose_apply {r : ℕ}
    (i : Fin r) (v : Lp ℝ 2 normalizedIntervalMeasure) (f : InitialAmplitudeL2HilbertField r) :
    sourceAmplitudeHiddenResponseSectionPostcompose i v f = inner ℝ v (f (some i)) := by
  rfl

/-- On standardized physical amplitudes, a scalar source-section response is
exactly the `L²` pairing against the physical initial hidden-response field. -/
theorem sourceAmplitudeHiddenResponseSectionPostcompose_standardized_apply
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (i : Fin r) (v : Lp ℝ 2 normalizedIntervalMeasure) :
    sourceAmplitudeHiddenResponseSectionPostcompose i v
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) =
      inner ℝ v (initialHiddenResponseL2LinearMap e i a) := by
  rw [sourceAmplitudeHiddenResponseSectionPostcompose_apply,
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_standardized_apply hn e]
  change inner ℝ v (initialAmplitudeL2HilbertLinearMap e a (some i)) = _
  rw [initialAmplitudeL2HilbertLinearMap_apply_some]

/-- The Euclidean source-section postcomposition has the same coordinate pairings. -/
theorem sourceAmplitudeHiddenResponseSectionEuclideanPostcompose_apply {r : ℕ}
    (v : Lp ℝ 2 normalizedIntervalMeasure) (f : InitialAmplitudeL2HilbertField r) (i : Fin r) :
    sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v f i = inner ℝ v (f (some i)) := by
  rfl

/-- The phase-conditioned source Gaussian remains jointly Gaussian after a
fixed hidden-response section postcomposition. -/
theorem hasGaussianLaw_sourceAmplitudeHiddenResponseSectionPostcompose
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (i : Fin r)
    (v : Lp ℝ 2 normalizedIntervalMeasure) :
    HasGaussianLaw
      (fun z ↦ sourceAmplitudeHiddenResponseSectionPostcompose i v
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) := by
  exact hasGaussianLaw_postcompose_sourceInitialAmplitudeL2HilbertEuclidean e
    (sourceAmplitudeHiddenResponseSectionPostcompose i v)

/-- The Euclidean vector of all hidden-response pairings is Gaussian. -/
theorem hasGaussianLaw_sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (v : Lp ℝ 2 normalizedIntervalMeasure) :
    HasGaussianLaw
      (fun z ↦ sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) := by
  exact hasGaussianLaw_postcompose_sourceInitialAmplitudeL2HilbertEuclidean e
    (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v)

/-- The Euclidean hidden-response section has the exact one-third source Gram covariance. -/
theorem covariance_sourceAmplitudeHiddenResponseSectionEuclideanPostcompose_inner
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : Lp ℝ 2 normalizedIntervalMeasure) (a b : EuclideanSpace ℝ (Fin r)) :
    cov[fun z ↦ inner ℝ a
          (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
      fun z ↦ inner ℝ b
          (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
      initializationProbabilitySpace n r] =
      (1 / 3 : ℝ) * inner ℝ a
        ((sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)
          (ContinuousLinearMap.adjoint
            ((sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v).comp
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)) b)) := by
  exact covariance_postcompose_sourceInitialAmplitudeL2HilbertEuclidean hn e
    (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v) a b

/-- A fifth singular-value margin for one Euclidean hidden-response section
gives the finite five-direction Gaussian small-ball estimate. -/
theorem exists_orthonormal_finFive_projection_smallBall_of_sourceAmplitudeHiddenResponseSection
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : Lp ℝ 2 normalizedIntervalMeasure)
    {σ u : ℝ} (hσ : 0 < σ)
    (hsingular : σ ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap)
      4) :
    ∃ a : Fin 5 → EuclideanSpace ℝ (Fin r), Orthonormal ℝ a ∧
      (initializationProbabilitySpace n r)
        {z | ∀ i, |inner ℝ (a i)
          (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))| ≤ u} ≤
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  simpa using
    exists_orthonormal_finFive_projection_smallBall_of_postcompose_sourceAmplitude
      hn e (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v) hσ hsingular

/-- The point-indexed source response is a literal Gaussian postcomposition. -/
theorem hasGaussianLaw_initialHiddenKickPointSourcePostcompose
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x : ℝ)
    (i : Fin r) :
    HasGaussianLaw
      (fun z ↦ initialHiddenKickPointSourcePostcompose fixed x i
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) :=
  hasGaussianLaw_sourceAmplitudeHiddenResponseSectionPostcompose e
    i (initialHiddenKickPointSectionL2 fixed x)

/-- The two-endpoint chord-indexed source response is a literal Gaussian postcomposition. -/
theorem hasGaussianLaw_initialHiddenKickChordSourcePostcompose
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ)
    (i : Fin r) :
    HasGaussianLaw
      (fun z ↦ initialHiddenKickChordSourcePostcompose fixed x y i
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) :=
  hasGaussianLaw_sourceAmplitudeHiddenResponseSectionPostcompose e
    i (initialHiddenKickChordSectionL2 fixed x y)

/-- The Euclidean point-indexed source response is a literal Gaussian postcomposition. -/
theorem hasGaussianLaw_initialHiddenKickPointSourceEuclideanPostcompose
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x : ℝ) :
    HasGaussianLaw
      (fun z ↦ initialHiddenKickPointSourceEuclideanPostcompose fixed x
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) :=
  hasGaussianLaw_sourceAmplitudeHiddenResponseSectionEuclideanPostcompose e
    (initialHiddenKickPointSectionL2 fixed x)

/-- The Euclidean chord-indexed source response is a literal Gaussian postcomposition. -/
theorem hasGaussianLaw_initialHiddenKickChordSourceEuclideanPostcompose
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ) :
    HasGaussianLaw
      (fun z ↦ initialHiddenKickChordSourceEuclideanPostcompose fixed x y
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) :=
  hasGaussianLaw_sourceAmplitudeHiddenResponseSectionEuclideanPostcompose e
    (initialHiddenKickChordSectionL2 fixed x y)

end

end MMNNTrain
