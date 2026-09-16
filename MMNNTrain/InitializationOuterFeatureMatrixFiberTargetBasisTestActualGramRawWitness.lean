import
  MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceActualWitness
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestMeanContinuity
import MMNNTrain.InitializationRawSupport
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Support

/-!
Continuity and support reduction for literal bounded two-target Gram witnesses.

One supported raw initialization with a positive actual determinant gives a
positive-measure determinant event, and therefore strict positivity of the
deterministic target reference.  Constructing such an initialization remains
an analytic task.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

private theorem ae_mem_unitInterval_normalizedIntervalMeasure_targetActualWitness :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)

private def rawTargetOuterFeature
    (n r : ℕ) (z : InitializationCoordinate n r → ℝ) (k : Fin n) (x : ℝ) : ℝ :=
  Real.sin ((initializationOuterFeatureMatrix n r z k).1 +
    outerFeatureMatrixRowPhaseOffset (outerFeatureMatrixEnvironmentTuple n r z) k
      (initializationOuterFeatureMatrix n r z k).2 x)

private theorem continuous_uncurry_rawTargetOuterFeature
    {n r : ℕ} (k : Fin n) :
    Continuous (fun zx : (InitializationCoordinate n r → ℝ) × ℝ ↦
      rawTargetOuterFeature n r zx.1 k zx.2) := by
  change Continuous (fun zx : (InitializationCoordinate n r → ℝ) × ℝ ↦
    Real.sin (zx.1 (.outerBias k) + ∑ i, zx.1 (.outerWeight k i) *
      (zx.1 (.hiddenBias i) + ∑ j, zx.1 (.hiddenWeight i j) *
        Real.sin (zx.1 (.innerFrequency j) * zx.2 + zx.1 (.innerPhase j)))))
  fun_prop

namespace RealTrigPolynomial

/-- One literal raw outer-row target coefficient is continuous in the full
initialization. -/
theorem continuous_rawTargetBasisTestCoefficient
    {n r : ℕ} (target : RealTrigPolynomial) (i : Fin 2) (k : Fin n) :
    Continuous (fun z : InitializationCoordinate n r → ℝ ↦
      outerFeatureMatrixFiberRowTestCoefficient (outerFeatureMatrixEnvironmentTuple n r z) k
        (initializationOuterFeatureMatrix n r z k)
        (target.centeredTargetL2BasisRepresentative i)) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hjoint : Continuous (fun zx : (InitializationCoordinate n r → ℝ) × ℝ ↦
      rawTargetOuterFeature n r zx.1 k zx.2 *
        target.centeredTargetL2BasisRepresentative i zx.2) :=
    (continuous_uncurry_rawTargetOuterFeature k).mul
      ((target.continuous_centeredTargetL2BasisRepresentative i).comp continuous_snd)
  have hrestricted : Continuous (fun z : InitializationCoordinate n r → ℝ ↦
      ∫ x in Set.Icc (-1 : ℝ) 1,
        rawTargetOuterFeature n r z k x *
          target.centeredTargetL2BasisRepresentative i x ∂normalizedIntervalMeasure) :=
    continuous_parametric_integral_of_continuous hjoint isCompact_Icc
  have hrestrict_eq (z : InitializationCoordinate n r → ℝ) :
      (∫ x in Set.Icc (-1 : ℝ) 1,
        rawTargetOuterFeature n r z k x *
          target.centeredTargetL2BasisRepresentative i x ∂normalizedIntervalMeasure) =
        outerFeatureMatrixFiberRowTestCoefficient (outerFeatureMatrixEnvironmentTuple n r z) k
          (initializationOuterFeatureMatrix n r z k)
          (target.centeredTargetL2BasisRepresentative i) := by
    change (∫ x in Set.Icc (-1 : ℝ) 1,
      rawTargetOuterFeature n r z k x *
        target.centeredTargetL2BasisRepresentative i x ∂normalizedIntervalMeasure) =
      ∫ x, rawTargetOuterFeature n r z k x *
        target.centeredTargetL2BasisRepresentative i x ∂normalizedIntervalMeasure
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_targetActualWitness] with x hx
    simp [hx]
  exact hrestricted.congr hrestrict_eq

/-- Every entry of the literal bounded target Gram is continuous in a raw
initialization. -/
theorem continuous_rawTargetGram_apply
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    Continuous (fun z : InitializationCoordinate n r → ℝ ↦
      target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j) := by
  unfold initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
    outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
    outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
  apply continuous_finsetSum
  intro k _
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
  exact
    (continuous_const.mul
      (target.continuous_rawTargetBasisTestCoefficient i k)).mul
      (continuous_const.mul
        (target.continuous_rawTargetBasisTestCoefficient j k))

/-- The literal bounded target Gram matrix is continuous in a raw
initialization. -/
theorem continuous_rawTargetGram
    {n r : ℕ} (target : RealTrigPolynomial) :
    Continuous (fun z : InitializationCoordinate n r → ℝ ↦
      target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z) := by
  exact continuous_matrix fun i j ↦
    target.continuous_rawTargetGram_apply i j

/-- The literal bounded target Gram determinant is continuous in a raw
initialization. -/
theorem continuous_rawTargetGram_det
    {n r : ℕ} (target : RealTrigPolynomial) :
    Continuous (fun z : InitializationCoordinate n r → ℝ ↦
      (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z).det) :=
  (target.continuous_rawTargetGram).matrix_det

/-- Raw initializations whose literal bounded target Gram has positive
determinant. -/
def rawTargetGramPositiveDetEvent
    (target : RealTrigPolynomial) (n r : ℕ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | 0 < (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z).det}

/-- Positivity of the literal raw target Gram determinant is an open event. -/
theorem isOpen_rawTargetGramPositiveDetEvent
    {n r : ℕ} (target : RealTrigPolynomial) :
    IsOpen (rawTargetGramPositiveDetEvent target n r) := by
  unfold rawTargetGramPositiveDetEvent
  exact isOpen_Ioi.preimage
    target.continuous_rawTargetGram_det

/-- A supported raw initialization with positive literal determinant creates
a positive-measure determinant event. -/
theorem measure_pos_rawTargetGramPositiveDetEvent
    {n r : ℕ} (target : RealTrigPolynomial) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).support)
    (hdet : 0 < (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
      n r z).det) :
    0 < (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (rawTargetGramPositiveDetEvent target n r) := by
  apply (Measure.mem_support_iff_forall z).mp hz
  apply
    (target.isOpen_rawTargetGramPositiveDetEvent).mem_nhds
  exact hdet

/-- Interior compact coordinates turn one positive literal raw target Gram
into a positive-measure determinant event. -/
theorem measure_pos_rawTargetGramPositiveDetEvent_of_interior
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (target : RealTrigPolynomial)
    {z : InitializationCoordinate n r → ℝ}
    (hfrequency : ∀ j, z (.innerFrequency j) ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, z (.innerPhase j) ∈ Set.Ioo (-1 : ℝ) 1)
    (houterBias : ∀ k, z (.outerBias k) ∈ Set.Ioo (-Real.pi) Real.pi)
    (hdet : 0 < (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
      n r z).det) :
    0 < (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (rawTargetGramPositiveDetEvent target n r) := by
  apply measure_pos_rawTargetGramPositiveDetEvent target
  · exact mem_support_initializationProbabilitySpace hn hr hfrequency hphase houterBias
  · exact hdet

/-- One interior raw target Gram witness forces a positive deterministic
target-reference determinant. -/
theorem det_targetBasisTestPopulationReference_pos_of_interior_rawTargetGram
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (target : RealTrigPolynomial)
    {z : InitializationCoordinate n r → ℝ}
    (hfrequency : ∀ j, z (.innerFrequency j) ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, z (.innerPhase j) ∈ Set.Ioo (-1 : ℝ) 1)
    (houterBias : ∀ k, z (.outerBias k) ∈ Set.Ioo (-Real.pi) Real.pi)
    (hdet : 0 < (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
      n r z).det) :
    0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det := by
  apply det_targetBasisTestPopulationReference_pos_of_actual_det_pos hn target
    (rawTargetGramPositiveDetEvent target n r)
  · exact measure_pos_rawTargetGramPositiveDetEvent_of_interior
      hn hr target hfrequency hphase houterBias hdet
  · intro y hy
    exact hy

end RealTrigPolynomial

end

end MMNNTrain
