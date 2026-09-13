import MMNNTrain.InitializationResidualShiftedLegendreTestMeasurability

/-!
Normalized shifted-Legendre residual tests.

The concrete shifted-Legendre tests supplied by Mathlib have squared norm
`(2m + 1)⁻¹` for the normalized source measure.  This module installs the
canonical scalar rescaling required by a future orthonormality certificate and
proves the finite residual-test norm remains jointly measurable.  It does not
assert that orthonormality itself.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The scalar that turns the degree-`m` shifted-Legendre test into its
standard normalized form. -/
def shiftedLegendreNormalization (m : ℕ) : ℝ :=
  Real.sqrt (2 * (m : ℝ) + 1)

/-- The canonical normalized `L²` shifted-Legendre test. -/
def normalizedShiftedLegendreTestL2 (m : ℕ) : Lp ℝ 2 normalizedIntervalMeasure :=
  shiftedLegendreNormalization m • shiftedLegendreTestL2 m

/-- The normalized first `M + 1` shifted-Legendre tests. -/
def normalizedShiftedLegendreTests (M : ℕ) :
    Fin (M + 1) → Lp ℝ 2 normalizedIntervalMeasure :=
  fun j ↦ normalizedShiftedLegendreTestL2 j

/-- The normalized family reused in each hidden-response coordinate. -/
def normalizedShiftedLegendreResponseTests (r M : ℕ) :
    Fin r → Fin (M + 1) → Lp ℝ 2 normalizedIntervalMeasure :=
  fun _ ↦ normalizedShiftedLegendreTests M

/-- The normalization scalar is strictly positive at every finite degree. -/
theorem shiftedLegendreNormalization_pos (m : ℕ) :
    0 < shiftedLegendreNormalization m := by
  unfold shiftedLegendreNormalization
  exact Real.sqrt_pos.2 (by positivity)

/-- Fixed normalized tests retain the finite Gaussian coefficient law. -/
theorem initialization_outputAmplitudeVector_hasGaussianLaw_normalizedShiftedLegendreAnalysis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    HasGaussianLaw (fun z ↦
      initialAmplitudeCoefficientPairContinuousLinearMap e
        (normalizedShiftedLegendreTests M) (normalizedShiftedLegendreResponseTests r M)
        (initializationOutputAmplitudeVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
  initialization_outputAmplitudeVector_hasGaussianLaw_finiteAnalysis e
    (normalizedShiftedLegendreTests M) (normalizedShiftedLegendreResponseTests r M)

namespace RealTrigPolynomial

/-- The normalized finite residual-test field is the coordinatewise scalar
rescaling of the existing shifted-Legendre test field. -/
theorem sourceInitialResidualL2FiniteTestField_eq_normalizedShiftedLegendreRescaling
    (target : RealTrigPolynomial) {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    target.sourceInitialResidualL2FiniteTestField e (normalizedShiftedLegendreTests M) xi =
      (EuclideanSpace.equiv (Fin (M + 1)) ℝ).symm
        (fun j ↦ shiftedLegendreNormalization j *
          target.sourceInitialResidualL2FiniteTestField e (shiftedLegendreTests M) xi j) := by
  ext j
  change inner ℝ (normalizedShiftedLegendreTestL2 j)
      (target.sourceInitialResidualL2Field e xi) =
    shiftedLegendreNormalization j *
      inner ℝ (shiftedLegendreTestL2 j) (target.sourceInitialResidualL2Field e xi)
  rw [normalizedShiftedLegendreTestL2, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]

/-- The scalar norm of the normalized finite residual-test vector is jointly
measurable in the non-amplitude environment and standardized amplitudes. -/
theorem measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_normalizedShiftedLegendreTests
    (target : RealTrigPolynomial) {n r M : ℕ} :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      target.sourceInitialResidualL2FiniteTestNorm ex.1
        (normalizedShiftedLegendreTests M) ex.2) := by
  simp_rw [sourceInitialResidualL2FiniteTestNorm_eq,
    sourceInitialResidualL2FiniteTestField_eq_normalizedShiftedLegendreRescaling,
    sourceInitialResidualL2FiniteTestField_eq_shiftedLegendreTestAnalysis]
  apply continuous_norm.measurable.comp
  apply (EuclideanSpace.equiv (Fin (M + 1)) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
  refine measurable_pi_lambda _ ?_
  intro j
  exact measurable_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin (M + 1) ↦ ℝ) j).measurable.comp
      (measurable_uncurry_sourceInitialResidualShiftedLegendreTestAnalysis target M))

end RealTrigPolynomial

end

end MMNNTrain
