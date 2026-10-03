import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeLinearFields
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeLift
import MMNNTrain.Model.Operators.OuterFeatureSynthesis

/-!
The initial amplitude output field as an actual element of the normalized
source `L²` space.  This realizes only the sine-synthesis component of the
source's pair of initial fields.  The vector-valued response field, Sobolev
regularity, compression, and spectral split remain separate obligations.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The normalized `L²` initial output synthesis obtained from a complementary
environment by its canonical zero-amplitude lift. -/
def initialOutputAmplitudeL2Synthesis {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  outerFeatureSynthesis
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 a

/-- The normalized `L²` initial output synthesis as a finite linear map of
the physical output-amplitude vector. -/
def initialOutputAmplitudeL2LinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    (Fin n → ℝ) →ₗ[ℝ] Lp ℝ 2 normalizedIntervalMeasure where
  toFun a := initialOutputAmplitudeL2Synthesis e a
  map_add' a b := by
    unfold initialOutputAmplitudeL2Synthesis outerFeatureSynthesis
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    unfold initialOutputAmplitudeL2Synthesis outerFeatureSynthesis
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    rfl

/-- The `L²` synthesis agrees almost everywhere with the direct environment
field used in the initial-kick factorization. -/
theorem initialOutputAmplitudeL2LinearMap_coeFn_ae {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    initialOutputAmplitudeL2LinearMap e a =ᵐ[normalizedIntervalMeasure]
      fun x => initialOutputAmplitudeLinearMap e x a := by
  change initialOutputAmplitudeL2Synthesis e a =ᵐ[normalizedIntervalMeasure]
    fun x => initialOutputAmplitudeLinearMap e x a
  have hfeature (k : Fin n) (x : ℝ) :
      outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k x =
        initialOuterFeatureFromEnvironment e k x := by
    rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  filter_upwards [outerFeatureSynthesis_coeFn_ae
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 a] with x hx
  change (outerFeatureSynthesis
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 a : ℝ → ℝ) x =
    ∑ k, a k * initialOuterFeatureFromEnvironment e k x
  rw [hx]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hfeature]

/-- On an initialized sample, the `L²` environment synthesis is the existing
finite outer-feature synthesis at the decoded parameters. -/
theorem initialOutputAmplitudeL2LinearMap_apply_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    initialOutputAmplitudeL2LinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) =
      outerFeatureSynthesis (decodeInitialization z).1 (decodeInitialization z).2
        (initializationOutputAmplitudeVector n r z) := by
  rw [Lp.ext_iff]
  filter_upwards [initialOutputAmplitudeL2LinearMap_coeFn_ae
      (nonAmplitudeEnvironmentTuple n r z) (initializationOutputAmplitudeVector n r z),
    outerFeatureSynthesis_coeFn_ae (decodeInitialization z).1 (decodeInitialization z).2
      (initializationOutputAmplitudeVector n r z)] with x hleft hright
  rw [hleft, hright]
  exact initialOutputAmplitudeLinearMap_apply_nonAmplitudeEnvironmentTuple z x

end

end MMNNTrain
