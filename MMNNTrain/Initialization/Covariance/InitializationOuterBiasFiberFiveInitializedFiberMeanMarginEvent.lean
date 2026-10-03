import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveInitializedGramMargin
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
The canonical initialized quadratic-margin event for the exact outer-bias
fiber-mean five-mode Gram matrix.

The event is the literal lower quadratic-form condition required by the
entrywise perturbation ledger.  Its measurability follows from closedness of
that condition in the finite matrix entries.  No lower-tail estimate for its
complement is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The initialized exact fiber-mean matrix is measurable entrywise. -/
theorem measurable_initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix_apply
    {n r : ℕ} (i j : Fin 5) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z i j) := by
  unfold initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix
  apply (measurable_sourceTrigonometricFiveNormalizedRowFiberMean i j).comp
  unfold outerBiasVectorEnvironmentTuple
  exact measurable_pi_lambda _ fun c ↦
    measurable_pi_apply (c : InitializationCoordinate n r)

/-- The initialized exact fiber-mean matrix is measurable. -/
theorem measurable_initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix
    {n r : ℕ} :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z) := by
  apply measurable_pi_lambda _
  intro i
  apply measurable_pi_lambda _
  intro j
  exact measurable_initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix_apply i j

/-- Lower quadratic-form bounds form a closed condition on finite real matrices. -/
theorem isClosed_setOf_finFive_quadratic_lower_bound (gamma : ℝ) :
    IsClosed {A : Matrix (Fin 5) (Fin 5) ℝ | ∀ x : Fin 5 → ℝ,
      gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec A x)} := by
  rw [show {A : Matrix (Fin 5) (Fin 5) ℝ | ∀ x : Fin 5 → ℝ,
      gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec A x)} =
      ⋂ x : Fin 5 → ℝ, {A | gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec A x)} by
        ext A
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
  apply isClosed_iInter
  intro x
  have hcontinuous : Continuous (fun A : Matrix (Fin 5) (Fin 5) ℝ ↦
      dotProduct x (Matrix.mulVec A x)) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact isClosed_le continuous_const hcontinuous

/-- The exact initialized environment event on which the dynamic fiber mean
has a quadratic lower margin `gamma`. -/
def initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
    {n r : ℕ} (gamma : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ x : Fin 5 → ℝ,
    gamma * dotProduct x x ≤ dotProduct x
      (Matrix.mulVec (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z) x)}

/-- The canonical initialized fiber-mean quadratic-margin event is measurable. -/
theorem measurableSet_initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
    {n r : ℕ} (gamma : ℝ) :
    MeasurableSet (initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
      (n := n) (r := r) gamma) := by
  unfold initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
  exact measurableSet_preimage
    measurable_initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix
    (isClosed_setOf_finFive_quadratic_lower_bound gamma).measurableSet

/-- Membership in the canonical event supplies the fiber-mean lower bound in
the exact form consumed by the initialized Gram margin ledger. -/
theorem quadratic_lower_initializationSourceTrigonometricFiveNormalizedRowFiberMean_of_mem
    {n r : ℕ} {gamma : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
      (n := n) (r := r) gamma) (x : Fin 5 → ℝ) :
    gamma * dotProduct x x ≤ dotProduct x
      (Matrix.mulVec (initializationSourceTrigonometricFiveNormalizedRowFiberMeanMatrix z) x) :=
  hz x

/-- The global initialized Gram margin ledger specializes to the canonical
fiber-mean margin event, leaving only its explicit complement charge. -/
theorem initialization_finiteFiveWidthRescaledRowGramMargin_measure_le_add_fiberMeanMarginEvent
    {n r : ℕ} (hn : n ≠ 0) {gamma epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationSourceTrigonometricFiveWidthRescaledRowGramMatrix (n := n) (r := r))
          gamma epsilon) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
            (n := n) (r := r) gamma)ᶜ := by
  apply initialization_finiteFiveWidthRescaledRowGramQuadraticMarginBadEvent_measure_le_add
    hn (initializationSourceTrigonometricFiveFiberMeanQuadraticMarginEvent
      (n := n) (r := r) gamma)
  · intro z hz x
    exact quadratic_lower_initializationSourceTrigonometricFiveNormalizedRowFiberMean_of_mem hz x
  · exact hepsilon

end

end MMNNTrain
