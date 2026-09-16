import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestMeanContinuity
import MMNNTrain.InitializationRawSupport

/-!
The topological lift from one supported positive fixed-fiber mean determinant
to the positive-measure hypothesis used by the population-reference bridge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The outer-feature common-environment projection is continuous. -/
theorem continuous_outerFeatureMatrixEnvironmentTuple (n r : ℕ) :
    Continuous (outerFeatureMatrixEnvironmentTuple n r) := by
  unfold outerFeatureMatrixEnvironmentTuple
  exact continuous_pi fun j ↦ continuous_apply (j : InitializationCoordinate n r)

namespace RealTrigPolynomial

/-- The initialized fixed-fiber target-mean determinant is continuous in the
full raw initialization. -/
theorem continuous_initializationOuterFeatureMatrixFiberTargetBasisTestMeanDet
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) :
    Continuous (fun z : InitializationCoordinate n r → ℝ ↦ Matrix.det (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j)) :=
  (target.continuous_det_outerFeatureMatrixFiberTargetBasisTestMeanMatrix hn).comp
    (continuous_outerFeatureMatrixEnvironmentTuple n r)

/-- The raw initializations whose fixed-fiber target mean has positive
determinant. -/
def initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent
    (target : RealTrigPolynomial) (n r : ℕ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | 0 < Matrix.det (fun i j ↦
    target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
      (outerFeatureMatrixEnvironmentTuple n r z) i j)}

/-- Positivity of the initialized fixed-fiber target-mean determinant is an
open event at nonzero width. -/
theorem isOpen_initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) :
    IsOpen
      (initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent
        target n r) := by
  unfold initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent
  exact isOpen_Ioi.preimage
    (target.continuous_initializationOuterFeatureMatrixFiberTargetBasisTestMeanDet hn)

/-- One supported initialization with positive fixed-fiber target-mean
determinant gives a positive-measure determinant event. -/
theorem measure_pos_initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).support)
    (hdet : 0 < Matrix.det (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j)) :
    0 < (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent
        target n r) := by
  apply (Measure.mem_support_iff_forall z).mp hz
  apply
    (target.isOpen_initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent
      hn).mem_nhds
  exact hdet

/-- Interior compact coordinates turn one positive fixed-fiber target mean
into the positive-measure event required by the reference positivity bridge. -/
theorem measure_pos_targetBasisTestPositiveMeanDetEvent_of_interior
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (target : RealTrigPolynomial)
    {z : InitializationCoordinate n r → ℝ}
    (hfrequency : ∀ j, z (.innerFrequency j) ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, z (.innerPhase j) ∈ Set.Ioo (-1 : ℝ) 1)
    (houterBias : ∀ k, z (.outerBias k) ∈ Set.Ioo (-Real.pi) Real.pi)
    (hdet : 0 < Matrix.det (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j)) :
    0 < (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent
        target n r) := by
  apply measure_pos_initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent
    hn target
  · exact mem_support_initializationProbabilitySpace hn hr hfrequency hphase houterBias
  · exact hdet

/-- A supported positive fixed-fiber target mean forces strict positivity of
the deterministic two-target population reference. -/
theorem det_targetBasisTestPopulationReference_pos_of_interior_mean_det
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (target : RealTrigPolynomial)
    {z : InitializationCoordinate n r → ℝ}
    (hfrequency : ∀ j, z (.innerFrequency j) ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, z (.innerPhase j) ∈ Set.Ioo (-1 : ℝ) 1)
    (houterBias : ∀ k, z (.outerBias k) ∈ Set.Ioo (-Real.pi) Real.pi)
    (hdet : 0 < Matrix.det (fun i j ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j)) :
    0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det := by
  apply det_targetBasisTestPopulationReference_pos_of_mean_det_pos hn target
    (initializationOuterFeatureMatrixFiberTargetBasisTestPositiveMeanDeterminantEvent target n r)
  · exact
      measure_pos_targetBasisTestPositiveMeanDetEvent_of_interior
        hn hr target hfrequency hphase houterBias hdet
  · intro z hz
    exact hz

end RealTrigPolynomial

end

end MMNNTrain
