import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeConditionalLaw
import Mathlib.MeasureTheory.Integral.Prod

/-!
Finite-coordinate measurability for the source initial-amplitude field.

The true finite Legendre compression is a Hilbert-space operator.  Before
choosing a measurable spectral projector, this file records a concrete
environment-dependent Gram matrix obtained by integrating the pointwise
source columns.  Its finite entries are measurable functions of the
non-amplitude environment.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The pointwise source column in one output/hidden-response Hilbert
component.  The `n⁻¹ᐟ²` normalization is the manuscript's standardized
amplitude scaling. -/
def sourceInitialAmplitudeCoordinateFunction {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) (x : ℝ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ *
    Option.rec (initialOuterFeatureFromEnvironment e k x)
      (fun i => initialHiddenResponseFeature e k i x) q

/-- The pointwise standardized source column is jointly measurable in the
non-amplitude environment and the source variable. -/
theorem measurable_uncurry_sourceInitialAmplitudeCoordinateFunction
    {n r : ℕ} (q : Option (Fin r)) (k : Fin n) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2) := by
  unfold sourceInitialAmplitudeCoordinateFunction
  apply measurable_const.mul
  cases q with
  | none => exact measurable_uncurry_initialOuterFeatureFromEnvironment k
  | some i => exact measurable_uncurry_initialHiddenResponseFeature k i

/-- The finite matrix of inner products of the standardized pointwise source
columns.  It is a concrete coordinate realization of the unprojected source
Gram field; the later Legendre compression can be compared to it without a
measurability choice of eigenspaces. -/
def sourceInitialAmplitudeCoordinateGram {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => ∑ q : Option (Fin r),
    ∫ x, sourceInitialAmplitudeCoordinateFunction e q k x *
      sourceInitialAmplitudeCoordinateFunction e q l x ∂normalizedIntervalMeasure

/-- Every entry of the concrete source Gram matrix is measurable in the
complementary finite initialization environment. -/
theorem measurable_sourceInitialAmplitudeCoordinateGram_apply
    {n r : ℕ} (k l : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      sourceInitialAmplitudeCoordinateGram e k l) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold sourceInitialAmplitudeCoordinateGram
  apply Finset.measurable_sum
  intro q hq
  have hjoint : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2 *
        sourceInitialAmplitudeCoordinateFunction ex.1 q l ex.2) :=
    (measurable_uncurry_sourceInitialAmplitudeCoordinateFunction q k).mul
      (measurable_uncurry_sourceInitialAmplitudeCoordinateFunction q l)
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

/-- The entire concrete source Gram matrix, viewed as a finite coordinate
function, is measurable in the non-amplitude environment. -/
theorem measurable_sourceInitialAmplitudeCoordinateGram_asFunction {n r : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
    fun k : Fin n => fun l : Fin n => sourceInitialAmplitudeCoordinateGram e k l)
    := by
  exact measurable_pi_lambda _ fun k =>
    measurable_pi_lambda _ fun l =>
      measurable_sourceInitialAmplitudeCoordinateGram_apply k l

/-- Apply the concrete source-coordinate Gram matrix to a raw finite
amplitude vector.  This is written componentwise so it carries the standard
finite product measurable structure without asking Lean for a separate
measurable-space instance on `Matrix`. -/
def sourceInitialAmplitudeCoordinateGramApply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ l, sourceInitialAmplitudeCoordinateGram e k l * ξ l

/-- The finite Gram-matrix image is jointly measurable in its environment
and its raw amplitude input. -/
theorem measurable_uncurry_sourceInitialAmplitudeCoordinateGramApply {n r : ℕ} :
    Measurable (fun ev : NonAmplitudeEnvironment n r × (Fin n → ℝ) =>
      sourceInitialAmplitudeCoordinateGramApply ev.1 ev.2) := by
  unfold sourceInitialAmplitudeCoordinateGramApply
  refine measurable_pi_lambda _ ?_
  intro k
  apply Finset.measurable_sum
  intro l hl
  exact (measurable_sourceInitialAmplitudeCoordinateGram_apply k l).comp measurable_fst |>.mul
    ((measurable_pi_apply l).comp measurable_snd)

end

end MMNNTrain
