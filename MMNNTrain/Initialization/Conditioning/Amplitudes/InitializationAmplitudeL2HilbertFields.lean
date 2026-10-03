import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenResponseL2Fields
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
The initial amplitude fields in the Hilbert direct sum required by the
manuscript's finite-rank projection.  The existing product field is useful
for algebra; this `PiLp 2` realization supplies the genuine finite direct-sum
`L²` geometry needed for orthogonal projection and finite-dimensional
Gaussian images.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The output field and all hidden-response fields as a finite Hilbert
direct sum of normalized source `L²` spaces.  `none` is the output component
and `some i` is hidden-response component `i`. -/
abbrev InitialAmplitudeL2HilbertField (r : ℕ) :=
  PiLp 2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure)

/-- The coordinatewise function-valued version of the Hilbert field map. -/
def initialAmplitudeL2HilbertCoordinateLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    (Fin n → ℝ) →ₗ[ℝ] (Option (Fin r) → Lp ℝ 2 normalizedIntervalMeasure) where
  toFun a q := Option.rec (initialOutputAmplitudeL2LinearMap e a)
    (fun i => initialHiddenResponseL2LinearMap e i a) q
  map_add' a b := by
    funext q
    cases q with
    | none => exact map_add (initialOutputAmplitudeL2LinearMap e) a b
    | some i => exact map_add (initialHiddenResponseL2LinearMap e i) a b
  map_smul' c a := by
    funext q
    cases q with
    | none => exact map_smul (initialOutputAmplitudeL2LinearMap e) c a
    | some i => exact map_smul (initialHiddenResponseL2LinearMap e i) c a

/-- The initial amplitude field as a linear map into the finite Hilbert
direct sum of its output and hidden-response components. -/
def initialAmplitudeL2HilbertLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    (Fin n → ℝ) →ₗ[ℝ] InitialAmplitudeL2HilbertField r :=
  (WithLp.linearEquiv 2 ℝ
    (Option (Fin r) → Lp ℝ 2 normalizedIntervalMeasure)).symm.toLinearMap.comp
      (initialAmplitudeL2HilbertCoordinateLinearMap e)

/-- Finite-dimensionality of the amplitude domain makes the Hilbert field
map continuous. -/
def initialAmplitudeL2HilbertContinuousLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    (Fin n → ℝ) →L[ℝ] InitialAmplitudeL2HilbertField r :=
  (initialAmplitudeL2HilbertLinearMap e).toContinuousLinearMap

/-- The output coordinate of the Hilbert field is the existing output
amplitude `L²` synthesis. -/
theorem initialAmplitudeL2HilbertLinearMap_apply_none {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    initialAmplitudeL2HilbertLinearMap e a none =
      initialOutputAmplitudeL2LinearMap e a := by
  rfl

/-- Each hidden coordinate of the Hilbert field is the existing hidden
response amplitude `L²` field. -/
theorem initialAmplitudeL2HilbertLinearMap_apply_some {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (i : Fin r) :
    initialAmplitudeL2HilbertLinearMap e a (some i) =
      initialHiddenResponseL2LinearMap e i a := by
  rfl

end

end MMNNTrain
