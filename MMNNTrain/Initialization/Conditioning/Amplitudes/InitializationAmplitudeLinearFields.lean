import MMNNTrain.Dynamics.Descent.FirstStepKernel
import MMNNTrain.Model.Network.InitialFeatureEnvironmentMeasurability
import Mathlib.Tactic

/-!
The two initial fields through which the output-amplitude block enters the
first hidden update.  They are represented in the raw amplitude coordinates
used by the Lean initialization law (rather than the manuscript's rescaled
standard Gaussian coordinates).  The module records exact finite-dimensional
algebra only; it contains no compression, spectral, or probability claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The initial sine-synthesis map, with the non-amplitude initialization
environment fixed. -/
def initialOutputAmplitudeLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (x : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ k, a k * initialOuterFeatureFromEnvironment e k x
  map_add' a b := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rfl

/-- The initial cosine--outer-weight response map, coordinatewise in the
hidden curve. -/
def initialHiddenResponseLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (i : Fin r) (x : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ k, a k * Real.cos (initialOuterPhaseFromEnvironment e k x) *
    initialOuterWeightFromEnvironment e k i
  map_add' a b := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rfl

/-- The amplitude-free component of the initial residual. -/
def initialResidualOffset {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (x : ℝ) : ℝ :=
  initialOutputBiasFromEnvironment e - target x

/-- On a raw initialized sample, the initial sine-synthesis map is the exact
output-amplitude contribution to the network. -/
theorem initialOutputAmplitudeLinearMap_apply_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (x : ℝ) :
    initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) x
        (initializationOutputAmplitudeVector n r z) =
      ∑ k, (decodeInitialization z).2.outputAmplitude k *
        outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x := by
  unfold initialOutputAmplitudeLinearMap
  change ∑ k, z (.outputAmplitude k) *
      initialOuterFeatureFromEnvironment (nonAmplitudeEnvironmentTuple n r z) k x =
    ∑ k, (decodeInitialization z).2.outputAmplitude k *
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x
  apply Finset.sum_congr rfl
  intro k hk
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  rfl

/-- On a raw initialized sample, the initial cosine--outer-weight response
map is exactly the hidden tangent coefficient. -/
theorem initialHiddenResponseLinearMap_apply_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (i : Fin r) (x : ℝ) :
    initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i x
        (initializationOutputAmplitudeVector n r z) =
      hiddenTangentCoefficient (decodeInitialization z).1 (decodeInitialization z).2 i x := by
  unfold initialHiddenResponseLinearMap hiddenTangentCoefficient
  change ∑ k, z (.outputAmplitude k) *
      Real.cos (initialOuterPhaseFromEnvironment (nonAmplitudeEnvironmentTuple n r z) k x) *
        initialOuterWeightFromEnvironment (nonAmplitudeEnvironmentTuple n r z) k i =
    ∑ k, (decodeInitialization z).2.outputAmplitude k *
      Real.cos (outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x) *
        (decodeInitialization z).1.outerWeight k i
  apply Finset.sum_congr rfl
  intro k hk
  rw [initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple,
    initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple]
  rfl

/-- The initialized residual factors as its amplitude-free offset plus the
initial sine-synthesis field. -/
theorem residual_decodeInitialization_eq_initialResidualOffset_add_amplitudeField
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : ℝ → ℝ) (x : ℝ) :
    residual (decodeInitialization z).1 (decodeInitialization z).2 target x =
      initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target x +
        initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) x
          (initializationOutputAmplitudeVector n r z) := by
  unfold residual network initialResidualOffset
  rw [← initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple]
  rw [initialOutputAmplitudeLinearMap_apply_nonAmplitudeEnvironmentTuple]
  ring

/-- The exact simultaneous first hidden update depends on the initialized
amplitude block only through the two named linear fields and the residual
offset. -/
theorem initialHiddenCoordinate_populationGradientStep_eq_amplitudeFields
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (eta x : ℝ) (i : Fin r) :
    hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target) eta)
        i x =
      initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x - eta *
        ∫ y,
          (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
            initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
              (initializationOutputAmplitudeVector n r z)) *
          initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
            (initializationOutputAmplitudeVector n r z) *
          innerKernelNumerator (decodeInitialization z).1 x y
            ∂normalizedIntervalMeasure := by
  rw [hiddenCoordinate_populationGradientStep_eq_integral_innerKernelNumerator
    (decodeInitialization z).1 (decodeInitialization z).2 htarget eta x i]
  rw [← initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]
  refine congrArg (fun q : ℝ =>
    initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x - eta * q) ?_
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← residual_decodeInitialization_eq_initialResidualOffset_add_amplitudeField]
  rw [initialHiddenResponseLinearMap_apply_nonAmplitudeEnvironmentTuple]

end

end MMNNTrain
