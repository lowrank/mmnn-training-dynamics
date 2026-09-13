import MMNNTrain.InitializationSourceAmplitudeGaussianCovariance
import MMNNTrain.InnerKernelRegularity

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

/-- The point-section postcomposition of the hidden-response source field. -/
def initialHiddenKickPointSourcePostcompose {n r : ℕ} (fixed : FixedParameters n r)
    (x : ℝ) (i : Fin r) : InitialAmplitudeL2HilbertField r →L[ℝ] ℝ :=
  sourceAmplitudeHiddenResponseSectionPostcompose i (initialHiddenKickPointSectionL2 fixed x)

/-- The chord-section postcomposition of the hidden-response source field. -/
def initialHiddenKickChordSourcePostcompose {n r : ℕ} (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) : InitialAmplitudeL2HilbertField r →L[ℝ] ℝ :=
  sourceAmplitudeHiddenResponseSectionPostcompose i (initialHiddenKickChordSectionL2 fixed x y)

/-- A source-section postcomposition applied to a component is precisely its `L²` pairing. -/
theorem sourceAmplitudeHiddenResponseSectionPostcompose_apply {r : ℕ}
    (i : Fin r) (v : Lp ℝ 2 normalizedIntervalMeasure) (f : InitialAmplitudeL2HilbertField r) :
    sourceAmplitudeHiddenResponseSectionPostcompose i v f = inner ℝ v (f (some i)) := by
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

end

end MMNNTrain
