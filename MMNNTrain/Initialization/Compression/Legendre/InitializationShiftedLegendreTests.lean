import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeFiniteAnalysis
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Topology.Algebra.Polynomial

/-!
Concrete shifted-Legendre test functions for the finite Euclidean analysis of
the initialized amplitude field.  The source interval is `[-1, 1]`, whereas
Mathlib's `Polynomial.shiftedLegendre` is naturally a polynomial on `[0, 1]`;
we therefore evaluate it at `(x + 1) / 2`.

This supplies deterministic finite test families to the existing Gaussian
coefficient theorem.  It deliberately makes no orthogonality, projection,
polynomial-tail, or Sobolev-approximation assertion; those are separate
analytic obligations in the manuscript's compression step.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The real-coefficient polynomial underlying one shifted-Legendre test. -/
def realShiftedLegendrePolynomial (m : ℕ) : Polynomial ℝ :=
  (Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)

/-- A shifted-Legendre test function on the manuscript's source interval
`[-1, 1]`. -/
def shiftedLegendreTest (m : ℕ) (x : ℝ) : ℝ :=
  (realShiftedLegendrePolynomial m).eval ((x + 1) / 2)

/-- Each concrete shifted-Legendre test is continuous on the source line. -/
theorem continuous_shiftedLegendreTest (m : ℕ) :
    Continuous (shiftedLegendreTest m) := by
  unfold shiftedLegendreTest
  exact (realShiftedLegendrePolynomial m).continuous.comp (by fun_prop)

/-- Each concrete shifted-Legendre test belongs to normalized source `L²`. -/
theorem shiftedLegendreTest_memLpTwo (m : ℕ) :
    MemLp (shiftedLegendreTest m) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (continuous_shiftedLegendreTest m).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_shiftedLegendreTest m).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The normalized source `L²` representative of one shifted-Legendre test. -/
def shiftedLegendreTestL2 (m : ℕ) : Lp ℝ 2 normalizedIntervalMeasure :=
  (shiftedLegendreTest_memLpTwo m).toLp (shiftedLegendreTest m)

/-- The `L²` representative agrees almost everywhere with its polynomial
test function. -/
theorem shiftedLegendreTestL2_coeFn_ae (m : ℕ) :
    shiftedLegendreTestL2 m =ᵐ[normalizedIntervalMeasure] shiftedLegendreTest m :=
  (shiftedLegendreTest_memLpTwo m).coeFn_toLp

/-- The first `M + 1` concrete shifted-Legendre tests, indexed in the form
used by the manuscript's finite polynomial compression. -/
def shiftedLegendreTests (M : ℕ) : Fin (M + 1) → Lp ℝ 2 normalizedIntervalMeasure :=
  fun j => shiftedLegendreTestL2 j

/-- Reusing the same deterministic polynomial family in every hidden-response
coordinate gives an entirely fixed componentwise test system. -/
def shiftedLegendreResponseTests (r M : ℕ) :
    Fin r → Fin (M + 1) → Lp ℝ 2 normalizedIntervalMeasure :=
  fun _ => shiftedLegendreTests M

/-- Conditional on a fixed non-amplitude environment, the finite collection
of shifted-Legendre coefficients of the initialized output and every hidden
response field is jointly Gaussian.  The claim is only about this fixed
finite Euclidean analysis map, not an `L²`-valued Gaussian law. -/
theorem initialization_outputAmplitudeVector_hasGaussianLaw_shiftedLegendreAnalysis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    HasGaussianLaw (fun z =>
      initialAmplitudeCoefficientPairContinuousLinearMap e
        (shiftedLegendreTests M) (shiftedLegendreResponseTests r M)
        (initializationOutputAmplitudeVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
  initialization_outputAmplitudeVector_hasGaussianLaw_finiteAnalysis e
    (shiftedLegendreTests M) (shiftedLegendreResponseTests r M)

end

end MMNNTrain
