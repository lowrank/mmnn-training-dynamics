import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFivePopulationReferenceActualWitness
import MMNNTrain.Model.Initialization.InitializationRawSupport
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Support

/-!
Continuity and support reduction for the raw trigonometric five-row Gram
certificate.

The analytic remaining task is to exhibit one supported environment with a
strictly positive raw determinant.  This file proves the economical
topological implication: such a witness already supplies a positive-measure
determinant-threshold event, hence the previously constructed reference
positivity and finite-margin interface applies.  It does not construct that
witness or give a quantitative tail.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory RealTrigPolynomial Set

noncomputable section

private theorem ae_mem_unitInterval_normalizedIntervalMeasure_rawWitness :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)

/-- The pointwise standardized source column is jointly continuous in the
non-amplitude environment and source variable. -/
theorem continuous_uncurry_sourceInitialAmplitudeCoordinateFunction
    {n r : ℕ} (q : Option (Fin r)) (k : Fin n) :
    Continuous (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2) := by
  unfold sourceInitialAmplitudeCoordinateFunction
  apply continuous_const.mul
  cases q with
  | none => exact continuous_uncurry_initialOuterFeatureFromEnvironment k
  | some i => exact continuous_uncurry_initialHiddenResponseFeature k i

/-- A trigonometric source-column analysis coefficient varies continuously
with the non-amplitude environment. -/
theorem continuous_sourceTrigonometricFiveAnalysisCoefficient
    {n r : ℕ} (j : Fin 5) (k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r =>
      sourceTrigonometricFiveAnalysisCoefficient e j k) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hjoint : Continuous (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      sourceInitialAmplitudeCoordinateFunction ex.1 none k ex.2 *
        trigonometricFiveTest j ex.2) :=
    (continuous_uncurry_sourceInitialAmplitudeCoordinateFunction none k).mul
      ((continuous_trigonometricFiveTest j).comp continuous_snd)
  have hrestricted : Continuous (fun e : NonAmplitudeEnvironment n r =>
      ∫ x in Set.Icc (-1 : ℝ) 1,
        sourceInitialAmplitudeCoordinateFunction e none k x *
          trigonometricFiveTest j x ∂normalizedIntervalMeasure) :=
    continuous_parametric_integral_of_continuous hjoint isCompact_Icc
  have hrestrict_eq (e : NonAmplitudeEnvironment n r) :
      (∫ x in Set.Icc (-1 : ℝ) 1,
        sourceInitialAmplitudeCoordinateFunction e none k x *
          trigonometricFiveTest j x ∂normalizedIntervalMeasure) =
      sourceTrigonometricFiveAnalysisCoefficient e j k := by
    rw [sourceTrigonometricFiveAnalysisCoefficient, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_rawWitness] with x hx
    simp [hx]
  exact hrestricted.congr hrestrict_eq

namespace RealTrigPolynomial

/-- Every raw trigonometric five-row Gram entry is continuous in the exposed
non-amplitude environment. -/
theorem continuous_sourceTrigonometricFiveOutputAnalysisRowGram_apply
    {n r : ℕ} (i j : Fin 5) :
    Continuous (fun e : NonAmplitudeEnvironment n r =>
      sourceTrigonometricFiveOutputAnalysisRowGram e i j) := by
  unfold sourceTrigonometricFiveOutputAnalysisRowGram
  apply continuous_finsetSum
  intro k _
  exact (continuous_sourceTrigonometricFiveAnalysisCoefficient i k).mul
    (continuous_sourceTrigonometricFiveAnalysisCoefficient j k)

/-- The raw trigonometric five-row Gram matrix is continuous entrywise. -/
theorem continuous_sourceTrigonometricFiveOutputAnalysisRowGram
    {n r : ℕ} :
    Continuous (fun e : NonAmplitudeEnvironment n r =>
      sourceTrigonometricFiveOutputAnalysisRowGram e) := by
  exact continuous_matrix fun i j =>
    continuous_sourceTrigonometricFiveOutputAnalysisRowGram_apply i j

/-- The raw trigonometric five-row Gram determinant is continuous in the
exposed non-amplitude environment. -/
theorem continuous_sourceTrigonometricFiveOutputAnalysisRowGram_det
    {n r : ℕ} :
    Continuous (fun e : NonAmplitudeEnvironment n r =>
      (sourceTrigonometricFiveOutputAnalysisRowGram e).det) :=
  continuous_sourceTrigonometricFiveOutputAnalysisRowGram.matrix_det

/-- A strictly positive raw determinant at a point of the law's support
creates a positive-measure strict determinant-threshold event. -/
theorem exists_pos_measure_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent_of_mem_support
    {n r : ℕ} {ν : Measure (NonAmplitudeEnvironment n r)}
    {e : NonAmplitudeEnvironment n r}
    (hsupport : e ∈ ν.support)
    (hdet : 0 < (sourceTrigonometricFiveOutputAnalysisRowGram e).det) :
    ∃ delta : ℝ, 0 < delta ∧ 0 < ν
      (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) delta) := by
  let delta := (sourceTrigonometricFiveOutputAnalysisRowGram e).det / 2
  let U : Set (NonAmplitudeEnvironment n r) := {y |
    delta < (sourceTrigonometricFiveOutputAnalysisRowGram y).det}
  have hdelta : 0 < delta := by
    dsimp only [delta]
    linarith
  have hUopen : IsOpen U := by
    dsimp only [U]
    exact isOpen_lt continuous_const
      continuous_sourceTrigonometricFiveOutputAnalysisRowGram_det
  have heU : e ∈ U := by
    dsimp only [U, delta]
    exact half_lt_self hdet
  have hU_nhds : U ∈ nhds e := hUopen.mem_nhds heU
  have hUpos : 0 < ν U := (Measure.mem_support_iff_forall e).mp hsupport U hU_nhds
  refine ⟨delta, hdelta, hUpos.trans_le (measure_mono ?_)⟩
  intro y hy
  change delta < (sourceTrigonometricFiveOutputAnalysisRowGram y).det at hy
  exact hy.le

end RealTrigPolynomial

/-- The supported-witness formulation reduces strict population-reference
positivity to one positive raw five-row determinant. -/
theorem det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_supported_rowGram
    {n r : ℕ} (hn : n ≠ 0) {e : NonAmplitudeEnvironment n r}
    (hsupport : e ∈ ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).support)
    (hdet : 0 < (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram e).det) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det := by
  obtain ⟨delta, hdelta, hmeasure⟩ :=
    exists_pos_measure_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent_of_mem_support
      hsupport hdet
  exact det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_map_rowGramDetEvent
    hn hdelta hmeasure

/-- An interior raw determinant witness already gives strict positivity of
the canonical population reference; its support is automatic from the exact
finite product law. -/
theorem det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_interior_rowGram
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) {z : InitializationCoordinate n r → ℝ}
    (hfrequency : ∀ j, z (.innerFrequency j) ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, z (.innerPhase j) ∈ Set.Ioo (-1 : ℝ) 1)
    (houterBias : ∀ k, z (.outerBias k) ∈ Set.Ioo (-Real.pi) Real.pi)
    (hdet : 0 < (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
      (nonAmplitudeEnvironmentTuple n r z)).det) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det := by
  exact det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_supported_rowGram
    hn (mem_support_nonAmplitudeEnvironmentTuple hn hr hfrequency hphase houterBias) hdet

end

end MMNNTrain
