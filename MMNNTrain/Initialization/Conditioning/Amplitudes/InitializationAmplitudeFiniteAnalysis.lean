import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeL2Pair
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeGaussianImages
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Finite Euclidean analysis of the paired initial amplitude field against fixed
normalized-`L²` test families.  This is the exact probability-compatible
interface that a later analytic Legendre compression will instantiate; no
projection or approximation property is assumed here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The finite output and coordinatewise hidden-response coefficient space. -/
abbrev InitialAmplitudeCoefficientPair (m r : ℕ) :=
  (Fin m → ℝ) × (Fin r → Fin m → ℝ)

/-- Analyze the two initial amplitude fields against fixed finite `L²` test
families. -/
def initialAmplitudeCoefficientPairLinearMap {n r m : ℕ}
    (e : NonAmplitudeEnvironment n r)
    (outputTests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (responseTests : Fin r → Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    (Fin n → ℝ) →ₗ[ℝ] InitialAmplitudeCoefficientPair m r where
  toFun a :=
    (fun j => inner ℝ (initialOutputAmplitudeL2LinearMap e a) (outputTests j),
      fun i j => inner ℝ (initialHiddenResponseL2LinearMap e i a) (responseTests i j))
  map_add' a b := by
    apply Prod.ext
    · funext j
      change inner ℝ (initialOutputAmplitudeL2LinearMap e (a + b)) (outputTests j) =
        inner ℝ (initialOutputAmplitudeL2LinearMap e a) (outputTests j) +
          inner ℝ (initialOutputAmplitudeL2LinearMap e b) (outputTests j)
      rw [map_add, inner_add_left]
    · funext i j
      change inner ℝ (initialHiddenResponseL2LinearMap e i (a + b)) (responseTests i j) =
        inner ℝ (initialHiddenResponseL2LinearMap e i a) (responseTests i j) +
          inner ℝ (initialHiddenResponseL2LinearMap e i b) (responseTests i j)
      rw [map_add, inner_add_left]
  map_smul' c a := by
    apply Prod.ext
    · funext j
      change inner ℝ (initialOutputAmplitudeL2LinearMap e (c • a)) (outputTests j) =
        c * inner ℝ (initialOutputAmplitudeL2LinearMap e a) (outputTests j)
      rw [map_smul, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]
    · funext i j
      change inner ℝ (initialHiddenResponseL2LinearMap e i (c • a)) (responseTests i j) =
        c * inner ℝ (initialHiddenResponseL2LinearMap e i a) (responseTests i j)
      rw [map_smul, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]

/-- The finite coefficient map is continuous because its amplitude domain is
finite-dimensional. -/
def initialAmplitudeCoefficientPairContinuousLinearMap {n r m : ℕ}
    (e : NonAmplitudeEnvironment n r)
    (outputTests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (responseTests : Fin r → Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    (Fin n → ℝ) →L[ℝ] InitialAmplitudeCoefficientPair m r :=
  (initialAmplitudeCoefficientPairLinearMap e outputTests responseTests).toContinuousLinearMap

/-- For every deterministic environment and deterministic finite test family,
the analyzed initialized amplitude field is jointly Gaussian in a finite
Euclidean coefficient space.  This does not assert a conditional law for a
random or adaptive choice of test family. -/
theorem initialization_outputAmplitudeVector_hasGaussianLaw_finiteAnalysis
    {n r m : ℕ} (e : NonAmplitudeEnvironment n r)
    (outputTests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (responseTests : Fin r → Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    HasGaussianLaw (fun z =>
      initialAmplitudeCoefficientPairContinuousLinearMap e outputTests responseTests
        (initializationOutputAmplitudeVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
  initialization_outputAmplitudeVector_hasGaussianLaw_map
    (initialAmplitudeCoefficientPairContinuousLinearMap e outputTests responseTests)

end

end MMNNTrain
