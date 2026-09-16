import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEvent
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorExplicitTargetTail

/-!
The explicit direct-Taylor fiber tail restricted to the measurable common
environment event.  This is the fiberwise input for conditional integration.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- On the measurable common-environment event, the explicit direct-Taylor
four-entry tail follows without an outer-row condition. -/
theorem measureReal_outerFeatureFiberDirectTaylor_fourEntryTail_of_mem_environment_explicit
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H ε : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (he : e ∈ outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (finiteTwoGramEntryDeviationBadEvent
        (target.outerFeatureMatrixFiberDirectTaylorRowSumMatrix e M)
        (target.outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix e M W) ε) ≤
      8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
        (directTaylorEnvironmentSummandCap n r W H M
          target.centeredTargetL2BasisNormCap) ε := by
  rcases mem_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent_bounds e he with
    ⟨hfrequency, hhidden⟩
  exact measureReal_outerFeatureFiberDirectTaylor_fourEntryTail_of_environment_row_cap_explicit
    e target M hW hH hfrequency hhidden hε

end RealTrigPolynomial

end

end MMNNTrain
