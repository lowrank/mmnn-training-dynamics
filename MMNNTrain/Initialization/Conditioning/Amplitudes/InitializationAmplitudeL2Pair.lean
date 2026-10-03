import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenResponseL2Fields
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
The paired normalized `L²` initial-amplitude field.  It is the exact
finite-dimensional `L²` precursor of the manuscript's Sobolev field pair;
no regularity upgrade, compression, or spectral assertion is made here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The scalar output field together with the finite family of hidden
response fields. -/
abbrev InitialAmplitudeL2FieldPair (r : ℕ) :=
  Lp ℝ 2 normalizedIntervalMeasure × (Fin r → Lp ℝ 2 normalizedIntervalMeasure)

/-- The paired initial `L²` field as a finite linear map of physical output
amplitudes, with the non-amplitude environment fixed. -/
def initialAmplitudeL2PairLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    (Fin n → ℝ) →ₗ[ℝ] InitialAmplitudeL2FieldPair r :=
  (initialOutputAmplitudeL2LinearMap e).prod (initialHiddenResponseL2VectorLinearMap e)

/-- Finite-dimensionality of the amplitude domain promotes the paired map to
a continuous linear map.  This does not by itself provide a probability-space
structure on the `L²` product codomain. -/
def initialAmplitudeL2PairContinuousLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    (Fin n → ℝ) →L[ℝ] InitialAmplitudeL2FieldPair r :=
  (initialAmplitudeL2PairLinearMap e).toContinuousLinearMap

/-- The paired environment map specializes to the already constructed output
synthesis and hidden-bias tangent-coordinate family on a raw sample. -/
theorem initialAmplitudeL2PairLinearMap_apply_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    initialAmplitudeL2PairLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) =
      (outerFeatureSynthesis (decodeInitialization z).1 (decodeInitialization z).2
          (initializationOutputAmplitudeVector n r z),
        fun i => tangentCoordinateFeatureL2 (decodeInitialization z).1
          (decodeInitialization z).2 (.hiddenBias i)) := by
  apply Prod.ext
  · exact initialOutputAmplitudeL2LinearMap_apply_nonAmplitudeEnvironmentTuple z
  · funext i
    exact initialHiddenResponseL2LinearMap_apply_nonAmplitudeEnvironmentTuple z i

end

end MMNNTrain
