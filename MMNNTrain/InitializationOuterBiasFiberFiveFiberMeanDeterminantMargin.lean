import MMNNTrain.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.InitializationOuterBiasFiberFiveFiberMeanPSD
import MMNNTrain.InitializationOuterBiasFiberFiveInitializedFiberMeanMarginEvent

/-!
Determinant-to-margin reduction for the outer-bias fiber mean.

The exact fiber mean is positive semidefinite and has trace at most `5n`.
Consequently, a lower determinant bound gives the precise quadratic margin
needed by the existing initialized Gram ledger.  This makes no claim about
the probability of that determinant lower bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A determinant lower bound for the frozen fiber mean gives its explicit
five-dimensional quadratic margin. -/
theorem quadratic_lower_sourceTrigonometricFiveNormalizedRowFiberMeanMatrix_of_det_lower
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) {delta : ℝ}
    (hdelta : delta ≤ (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e).det)
    (x : Fin 5 → ℝ) :
    (delta / (5 * (n : ℝ)) ^ 4) * dotProduct x x ≤
      dotProduct x (Matrix.mulVec (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) x) := by
  have hn_real : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  exact Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e)
    (posSemidef_sourceTrigonometricFiveNormalizedRowFiberMeanMatrix hn e)
    hdelta (trace_sourceTrigonometricFiveNormalizedRowFiberMeanMatrix_le_five_mul_width hn e)
    (by positivity) x

/-- The same determinant certificate gives the initialized fiber-mean margin
in the exact form used by the global five-mode ledger. -/
theorem quadratic_lower_initializedFiberMean_of_det_lower
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) {delta : ℝ}
    (hdelta : delta ≤
      (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z).det)
    (x : Fin 5 → ℝ) :
    (delta / (5 * (n : ℝ)) ^ 4) * dotProduct x x ≤ dotProduct x
      (Matrix.mulVec (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z) x) := by
  exact quadratic_lower_sourceTrigonometricFiveNormalizedRowFiberMeanMatrix_of_det_lower hn
    (outerBiasVectorEnvironmentTuple n r z) hdelta x

/-- The initialized fiber-mean determinant threshold event. -/
def initializationSourceTrigonometricFiveFiberMeanDeterminantEvent
    {n r : ℕ} (delta : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | delta ≤ (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z).det}

/-- The initialized fiber-mean determinant is measurable. -/
theorem measurable_initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix_det
    {n r : ℕ} :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      measurable_initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix_apply
        (sigma i) i

/-- The determinant threshold event is measurable. -/
theorem measurableSet_initializationSourceTrigonometricFiveFiberMeanDeterminantEvent
    {n r : ℕ} (delta : ℝ) :
    MeasurableSet (initializationSourceTrigonometricFiveFiberMeanDeterminantEvent
      (n := n) (r := r) delta) := by
  unfold initializationSourceTrigonometricFiveFiberMeanDeterminantEvent
  exact measurableSet_le measurable_const
    measurable_initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix_det

/-- The determinant event is contained in the existing canonical quadratic
margin event with its explicit determinant/trace margin. -/
theorem initializationSourceTrigonometricFiveFiberMeanDeterminantEvent_subset_quadraticMargin
    {n r : ℕ} (hn : n ≠ 0) (delta : ℝ) :
    initializationSourceTrigonometricFiveFiberMeanDeterminantEvent (n := n) (r := r) delta ⊆
      initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
        (n := n) (r := r) (delta / (5 * (n : ℝ)) ^ 4) := by
  intro z hz x
  exact quadratic_lower_initializedFiberMean_of_det_lower hn z hz x

/-- The unresolved fiber-mean quadratic-margin complement is bounded by the
complement of the concrete determinant threshold event. -/
theorem initialization_fiberMeanQuadraticMarginEvent_compl_measure_le_detEvent_compl
    {n r : ℕ} (hn : n ≠ 0) (delta : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
          (n := n) (r := r) (delta / (5 * (n : ℝ)) ^ 4))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceTrigonometricFiveFiberMeanDeterminantEvent
          (n := n) (r := r) delta)ᶜ := by
  apply measure_mono
  exact Set.compl_subset_compl.mpr
    (initializationSourceTrigonometricFiveFiberMeanDeterminantEvent_subset_quadraticMargin
      hn delta)

/-- The initialized five-mode Gram ledger now has one concrete remaining
analytic charge: failure of the fiber-mean determinant threshold. -/
theorem initialization_finiteFiveWidthRescaledRowGramMargin_measure_le_add_fiberMeanDeterminantEvent
    {n r : ℕ} (hn : n ≠ 0) {delta epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
          (delta / (5 * (n : ℝ)) ^ 4) epsilon) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceTrigonometricFiveFiberMeanDeterminantEvent
            (n := n) (r := r) delta)ᶜ := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
          (delta / (5 * (n : ℝ)) ^ 4) epsilon) ≤
        50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
              (n := n) (r := r) (delta / (5 * (n : ℝ)) ^ 4))ᶜ :=
      initialization_finiteFiveWidthRescaledRowGramMargin_measure_le_add_fiberMeanMarginEvent
        hn hepsilon
    _ ≤ 50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceTrigonometricFiveFiberMeanDeterminantEvent
            (n := n) (r := r) delta)ᶜ :=
      add_le_add_right
        (initialization_fiberMeanQuadraticMarginEvent_compl_measure_le_detEvent_compl hn delta) _

end

end MMNNTrain
