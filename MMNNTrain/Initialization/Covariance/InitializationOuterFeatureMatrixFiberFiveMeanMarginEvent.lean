import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveInitializedFiberMeanMarginEvent
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveInitializedGramMargin

/-!
The measurable population-margin event for the complete-row five-mode Gram.

It records the exact remaining analytic event: strict quadratic positivity of
the product-row population matrix conditional on the common environment.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Each entry of the complete-row product population matrix is measurable
under the initialization law. -/
theorem measurable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply
    {n r : ℕ} (i j : Fin 5) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j) := by
  unfold initializationOuterFeatureMatrixFiberFiveMeanMatrix
  apply (measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean i j).comp
  unfold outerFeatureMatrixEnvironmentTuple
  exact measurable_pi_lambda _ fun c ↦
    measurable_pi_apply (c : InitializationCoordinate n r)

/-- The complete-row product population matrix is measurable. -/
theorem measurable_initializationOuterFeatureMatrixFiberFiveMeanMatrix
    {n r : ℕ} :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationOuterFeatureMatrixFiberFiveMeanMatrix z) := by
  apply measurable_pi_lambda _
  intro i
  apply measurable_pi_lambda _
  intro j
  exact measurable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply i j

/-- The common-environment event on which the complete-row population matrix
has quadratic lower margin `gamma`. -/
def initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
    {n r : ℕ} (gamma : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ x : Fin 5 → ℝ,
    gamma * dotProduct x x ≤ dotProduct x
      (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x)}

/-- The exact complete-row population-margin event is measurable. -/
theorem measurableSet_initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
    {n r : ℕ} (gamma : ℝ) :
    MeasurableSet (initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
      (n := n) (r := r) gamma) := by
  unfold initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
  exact measurableSet_preimage measurable_initializationOuterFeatureMatrixFiberFiveMeanMatrix
    (isClosed_setOf_finFive_quadratic_lower_bound gamma).measurableSet

/-- Membership in the population-margin event supplies the exact quadratic
lower bound consumed by the complete-row dynamic-center ledger. -/
theorem quadratic_lower_initializationOuterFeatureMatrixFiberFiveMean_of_mem
    {n r : ℕ} {gamma : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
      (n := n) (r := r) gamma) (x : Fin 5 → ℝ) :
    gamma * dotProduct x x ≤ dotProduct x
      (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x) :=
  hz x

/-- The complete-row Gram-margin failure is controlled by its finite
Hoeffding charge and the complement of the canonical population-margin event. -/
theorem initializationOuterFeatureMatrixFiniteFiveMargin_measure_le_add_meanMarginEvent
    {n r : ℕ} (hn : n ≠ 0) {gamma epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          gamma epsilon) ≤
      50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
            (n := n) (r := r) gamma)ᶜ := by
  apply initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_measure_le_add
    hn (initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
      (n := n) (r := r) gamma)
  · intro z hz x
    exact quadratic_lower_initializationOuterFeatureMatrixFiberFiveMean_of_mem hz x
  · exact hepsilon

end

end MMNNTrain
