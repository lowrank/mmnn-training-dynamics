import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveMatrixDeterminantStability
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveMeanDeterminantMargin

/-!
The complete-row margin reduced to a finite reference-covariance event.

This file is a deterministic and measure-theoretic splice only.  It does not
construct the reference covariance or prove its convergence tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The event that the complete-row population mean is in a prescribed
entrywise neighborhood of a reference five-by-five covariance. -/
def initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
    {n r : ℕ} (A rho : Matrix (Fin 5) (Fin 5) ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | finiteFiveMatrixEntrywiseClose A
    (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) rho}

/-- The finite entrywise reference event is measurable. -/
theorem measurableSet_initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
    {n r : ℕ} (A rho : Matrix (Fin 5) (Fin 5) ℝ) :
    MeasurableSet (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
      (n := n) (r := r) A rho) := by
  unfold initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
    finiteFiveMatrixEntrywiseClose
  rw [show {z : InitializationCoordinate n r → ℝ |
      ∀ i j, |initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j - A i j| < rho i j} =
    ⋂ i : Fin 5, ⋂ j : Fin 5,
      {z : InitializationCoordinate n r → ℝ |
        |initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j - A i j| < rho i j} by
      ext z
      simp]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_lt
    (continuous_abs.measurable.comp
      ((measurable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply i j).sub
        measurable_const)) measurable_const

/-- A reference event inside a determinant-stable neighborhood implies the
corresponding complete-row mean determinant event. -/
theorem initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent_subset_detEvent
    {n r : ℕ} (A rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hstable : ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose A B rho → A.det / 2 ≤ B.det) :
    initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
        (n := n) (r := r) A rho ⊆
      initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
        (n := n) (r := r) (A.det / 2) := by
  intro z hz
  exact hstable _ hz

/-- A positive reference determinant reduces the actual complete-row Gram
failure probability to the existing bounded-row charge plus the failure of a
finite entrywise reference-convergence event. -/
theorem exists_initializationOuterFeatureMatrixFiniteFiveMargin_measure_le_add_referenceEvent
    {n r : ℕ} (hn : n ≠ 0) (A : Matrix (Fin 5) (Fin 5) ℝ) (hA : 0 < A.det)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    ∃ rho : Matrix (Fin 5) (Fin 5) ℝ, (∀ i j, 0 < rho i j) ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (finiteFiveGramQuadraticMarginBadEvent
            (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix
              (n := n) (r := r))
            ((A.det / 2) / (5 * (n : ℝ)) ^ 4) epsilon) ≤
        50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
              (n := n) (r := r) A rho)ᶜ := by
  obtain ⟨rho, hrho, hstable⟩ :=
    exists_finiteFiveMatrixEntrywiseClose_det_lower_half_of_det_pos A hA
  refine ⟨rho, hrho, ?_⟩
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix
            (n := n) (r := r))
          ((A.det / 2) / (5 * (n : ℝ)) ^ 4) epsilon) ≤
        50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
              (n := n) (r := r) (A.det / 2))ᶜ :=
      initializationOuterFeatureMatrixFiniteFiveMargin_measure_le_add_meanDeterminantEvent
        hn hepsilon
    _ ≤ 50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
              (n := n) (r := r) A rho)ᶜ := by
      apply add_le_add_right
      apply measure_mono
      exact Set.compl_subset_compl.mpr
        (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent_subset_detEvent
          A rho hstable)

end

end MMNNTrain
