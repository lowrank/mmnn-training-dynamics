import MMNNTrain.InitializationOuterFeatureMatrixFiberFiveMeanReferenceMargin
import MMNNTrain.InitializationOuterFeatureMatrixFiberFivePopulationReferencePSD

/-!
The canonical complete-row population reference in the initialized Gram
ledger.

This module has no new analytic hypothesis: it makes the named unconditional
reference the input to the existing determinant-continuity and centered-union
pipeline.  Strict positivity and the reference-convergence tail remain the
substantive open estimates.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A determinant lower bound for the canonical unconditional complete-row
reference gives its explicit five-dimensional quadratic margin. -/
theorem quadratic_lower_initializationOuterFeatureMatrixFiberFivePopulationReference_of_det_lower
    {n r : ℕ} (hn : n ≠ 0) {delta : ℝ}
    (hdelta : delta ≤ (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det)
    (x : Fin 5 → ℝ) :
    (delta / (5 * (n : ℝ)) ^ 4) * dotProduct x x ≤
      dotProduct x (Matrix.mulVec
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r) x) := by
  have hn_real : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  exact Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r)
    (posSemidef_initializationOuterFeatureMatrixFiberFivePopulationReference hn)
    hdelta
    (trace_initializationOuterFeatureMatrixFiberFivePopulationReference_le_five_mul_width hn)
    (by positivity) x

/-- A positive determinant of the canonical unconditional reference reduces
the initialized empirical five-mode margin to its finite entrywise
reference-convergence event. -/
theorem exists_initializationOuterFeatureMatrixFiniteFiveMargin_measure_le_add_populationReference
    {n r : ℕ} (hn : n ≠ 0)
    (hreference : 0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    ∃ rho : Matrix (Fin 5) (Fin 5) ℝ, (∀ i j, 0 < rho i j) ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (finiteFiveGramQuadraticMarginBadEvent
            (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix
              (n := n) (r := r))
            (((initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2) /
              (5 * (n : ℝ)) ^ 4) epsilon) ≤
        50 * ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1))) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
              (n := n) (r := r)
              (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho)ᶜ := by
  exact exists_initializationOuterFeatureMatrixFiniteFiveMargin_measure_le_add_referenceEvent
    hn (initializationOuterFeatureMatrixFiberFivePopulationReference n r) hreference hepsilon

end

end MMNNTrain
