import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2FiniteTestNormConditional
import MMNNTrain.Initialization.Covariance.InitializationSourceGramMeasurability
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveTests
import Mathlib.MeasureTheory.Integral.Prod

/-!
Joint measurability of the initialized residual against the explicit
five-mode trigonometric test family.

The residual small-ball ledger requires a scalar finite-test norm, rather
than a measurable ambient `Lp` residual.  This module represents the five
coordinates through integrals of the already measurable source columns and
then proves that scalar norm measurable.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The `j`th trigonometric coefficient of the `k`th standardized output
source column. -/
def sourceTrigonometricFiveAnalysisCoefficient {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (j : Fin 5) (k : Fin n) : ℝ :=
  ∫ x, sourceInitialAmplitudeCoordinateFunction e none k x * trigonometricFiveTest j x
    ∂normalizedIntervalMeasure

/-- A trigonometric source-column analysis coefficient is measurable in the
complete non-amplitude environment. -/
theorem measurable_sourceTrigonometricFiveAnalysisCoefficient
    {n r : ℕ} (j : Fin 5) (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceTrigonometricFiveAnalysisCoefficient e j k) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold sourceTrigonometricFiveAnalysisCoefficient
  have hjoint : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      sourceInitialAmplitudeCoordinateFunction ex.1 none k ex.2 *
        trigonometricFiveTest j ex.2) :=
    (measurable_uncurry_sourceInitialAmplitudeCoordinateFunction none k).mul
      ((continuous_trigonometricFiveTest j).measurable.comp measurable_snd)
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

namespace RealTrigPolynomial

/-- The finite trigonometric analysis of the affine standardized initial
residual. -/
noncomputable def sourceInitialResidualTrigonometricFiveTestAnalysis
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) : EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm fun j ↦
    initialOutputBiasFromEnvironment e * inner ℝ (trigonometricFiveTestL2 j) oneL2 -
      inner ℝ (trigonometricFiveTestL2 j) target.evalL2 +
        ∑ k, xi k * sourceTrigonometricFiveAnalysisCoefficient e j k

/-- A trigonometric test of a single output source column is its explicit
finite integral analysis coefficient. -/
theorem inner_trigonometricFiveTestL2_sourceInitialAmplitudeOutput_basisFun_eq_analysisCoefficient
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (j : Fin 5) (k : Fin n) :
    inner ℝ (trigonometricFiveTestL2 j)
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k)) =
      sourceTrigonometricFiveAnalysisCoefficient e j k := by
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_basisFun,
    L2.inner_def, sourceTrigonometricFiveAnalysisCoefficient]
  apply integral_congr_ae
  filter_upwards [trigonometricFiveTestL2_coeFn_ae j,
    Lp.coeFn_smul (Real.sqrt (n : ℝ))⁻¹
      (outerFeatureL2 (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k),
    outerFeatureL2_coeFn_ae
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k] with x htest hsmul hfeature
  rw [htest, hsmul, Real.inner_apply, Pi.smul_apply, hfeature,
    ← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  unfold sourceInitialAmplitudeCoordinateFunction
  ring

/-- Pairing a trigonometric test against the source-amplitude output is the
finite synthesis of the measurable column coefficients. -/
theorem inner_trigonometricFiveTestL2_sourceInitialAmplitudeOutput_eq_analysis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    inner ℝ (trigonometricFiveTestL2 j)
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi) =
      ∑ k, xi k * sourceTrigonometricFiveAnalysisCoefficient e j k := by
  calc
    inner ℝ (trigonometricFiveTestL2 j)
        (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi) =
        ∑ k, xi k * inner ℝ (trigonometricFiveTestL2 j)
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
            (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
      nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr xi]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right,
        EuclideanSpace.basisFun_repr]
    _ = ∑ k, xi k * sourceTrigonometricFiveAnalysisCoefficient e j k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [inner_trigonometricFiveTestL2_sourceInitialAmplitudeOutput_basisFun_eq_analysisCoefficient]

/-- The finite trigonometric residual-test field is exactly its measurable
coordinate analysis. -/
theorem sourceInitialResidualL2FiniteTestField_eq_trigonometricFiveTestAnalysis
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    target.sourceInitialResidualL2FiniteTestField e trigonometricFiveTests xi =
      target.sourceInitialResidualTrigonometricFiveTestAnalysis e xi := by
  ext j
  change inner ℝ (trigonometricFiveTestL2 j) (target.sourceInitialResidualL2Field e xi) =
    initialOutputBiasFromEnvironment e * inner ℝ (trigonometricFiveTestL2 j) oneL2 -
      inner ℝ (trigonometricFiveTestL2 j) target.evalL2 +
        ∑ k, xi k * sourceTrigonometricFiveAnalysisCoefficient e j k
  unfold sourceInitialResidualL2Field initialResidualL2Offset
  rw [inner_add_right, inner_sub_right, inner_smul_right]
  rw [inner_trigonometricFiveTestL2_sourceInitialAmplitudeOutput_eq_analysis]

/-- The trigonometric finite residual analysis is jointly measurable in the
complete non-amplitude environment and standardized amplitude vector. -/
theorem measurable_uncurry_sourceInitialResidualTrigonometricFiveTestAnalysis
    (target : RealTrigPolynomial) {n r : ℕ} :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      target.sourceInitialResidualTrigonometricFiveTestAnalysis ex.1 ex.2) := by
  have hcoordinate (k : Fin n) :
      Measurable (fun xi : InitialAmplitudeEuclideanSpace n ↦ xi k) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).measurable
  apply (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
  refine measurable_pi_lambda _ ?_
  intro j
  apply Measurable.add
  · apply Measurable.sub
    · exact ((measurable_initialOutputBiasFromEnvironment.comp measurable_fst).mul measurable_const)
    · exact measurable_const
  · apply Finset.measurable_sum
    intro k _
    exact ((hcoordinate k).comp measurable_snd).mul
      ((measurable_sourceTrigonometricFiveAnalysisCoefficient j k).comp measurable_fst)

/-- The scalar norm of the finite trigonometric residual-test vector is
jointly measurable, discharging the corresponding conditional-law premise. -/
theorem measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_trigonometricFiveTests
    (target : RealTrigPolynomial) {n r : ℕ} :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      target.sourceInitialResidualL2FiniteTestNorm ex.1 trigonometricFiveTests ex.2) := by
  simp_rw [sourceInitialResidualL2FiniteTestNorm_eq,
    sourceInitialResidualL2FiniteTestField_eq_trigonometricFiveTestAnalysis]
  exact continuous_norm.measurable.comp
    (measurable_uncurry_sourceInitialResidualTrigonometricFiveTestAnalysis target)

end RealTrigPolynomial

end

end MMNNTrain
