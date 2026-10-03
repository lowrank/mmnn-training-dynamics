import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveMeanMarginEvent
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveMeanPSD

/-!
Determinant-to-margin reduction for the complete-row product population Gram.

This turns a positive determinant event into the exact quadratic margin needed
by the initialized Gram ledger.  No determinant lower-tail estimate is proved.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A determinant lower bound for a complete-row product population matrix
gives its explicit five-dimensional quadratic margin. -/
theorem quadratic_lower_outerFeatureMatrixFiberFiveMeanMatrix_of_det_lower
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) {delta : ℝ}
    (hdelta : delta ≤ Matrix.det (fun i j ↦
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j))
    (x : Fin 5 → ℝ) :
    (delta / (5 * (n : ℝ)) ^ 4) * dotProduct x x ≤
      dotProduct x (Matrix.mulVec
        (fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j) x) := by
  have hn_real : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  exact Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (fun i j ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j)
    (posSemidef_outerFeatureMatrixFiberFiveMeanMatrix hn e) hdelta
    (trace_outerFeatureMatrixFiberFiveMeanMatrix_le_five_mul_width hn e) (by positivity) x

/-- The same determinant certificate gives the initialized complete-row
population margin in the form consumed by the global dynamic-center ledger. -/
theorem quadratic_lower_initializationOuterFeatureMatrixFiberFiveMean_of_det_lower
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) {delta : ℝ}
    (hdelta : delta ≤ (initializationOuterFeatureMatrixFiberFiveMeanMatrix z).det)
    (x : Fin 5 → ℝ) :
    (delta / (5 * (n : ℝ)) ^ 4) * dotProduct x x ≤ dotProduct x
      (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x) := by
  exact quadratic_lower_outerFeatureMatrixFiberFiveMeanMatrix_of_det_lower hn
    (outerFeatureMatrixEnvironmentTuple n r z) hdelta x

/-- The initialized complete-row product population determinant threshold
event. -/
def initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
    {n r : ℕ} (delta : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | delta ≤ (initializationOuterFeatureMatrixFiberFiveMeanMatrix z).det}

/-- The complete-row product population determinant is measurable. -/
theorem measurable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_det
    {n r : ℕ} :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      (initializationOuterFeatureMatrixFiberFiveMeanMatrix z).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      measurable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply (sigma i) i

/-- The initialized complete-row population determinant event is measurable. -/
theorem measurableSet_initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
    {n r : ℕ} (delta : ℝ) :
    MeasurableSet (initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
      (n := n) (r := r) delta) := by
  unfold initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
  exact measurableSet_le measurable_const
    measurable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_det

/-- The determinant event is contained in the corresponding explicit
complete-row quadratic-margin event. -/
theorem initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent_subset_quadraticMargin
    {n r : ℕ} (hn : n ≠ 0) (delta : ℝ) :
    initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent (n := n) (r := r) delta ⊆
      initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
        (n := n) (r := r) (delta / (5 * (n : ℝ)) ^ 4) := by
  intro z hz x
  exact quadratic_lower_initializationOuterFeatureMatrixFiberFiveMean_of_det_lower hn z hz x

/-- Failure of the complete-row quadratic-margin event is bounded by the
complement of its explicit determinant threshold event. -/
theorem initializationOuterFeatureMatrixFiberFiveMeanMargin_compl_measure_le_detEvent_compl
    {n r : ℕ} (hn : n ≠ 0) (delta : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
          (n := n) (r := r) (delta / (5 * (n : ℝ)) ^ 4))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
          (n := n) (r := r) delta)ᶜ := by
  apply measure_mono
  exact Set.compl_subset_compl.mpr
    (initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent_subset_quadraticMargin
      hn delta)

/-- The complete-row initialized Gram ledger has one concrete remaining
analytic charge: failure of its product-population determinant threshold. -/
theorem initializationOuterFeatureMatrixFiniteFiveMargin_measure_le_add_meanDeterminantEvent
    {n r : ℕ} (hn : n ≠ 0) {delta epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          (delta / (5 * (n : ℝ)) ^ 4) epsilon) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
            (n := n) (r := r) delta)ᶜ := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          (delta / (5 * (n : ℝ)) ^ 4) epsilon) ≤
        50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
              (n := n) (r := r) (delta / (5 * (n : ℝ)) ^ 4))ᶜ :=
      initializationOuterFeatureMatrixFiniteFiveMargin_measure_le_add_meanMarginEvent
        hn hepsilon
    _ ≤ 50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
            (n := n) (r := r) delta)ᶜ :=
      add_le_add_right
        (initializationOuterFeatureMatrixFiberFiveMeanMargin_compl_measure_le_detEvent_compl
          hn delta) _

end

end MMNNTrain
