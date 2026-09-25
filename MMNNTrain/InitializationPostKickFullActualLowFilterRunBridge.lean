import MMNNTrain.InitializationPostKickFullActualLowFilterEntryBudget
import MMNNTrain.InitializedRun
import MMNNTrain.ScheduledFixedFilterCaptureOrPLPrefix

/-!
# Literal post-kick low filter as the scheduled run's fixed entry filter

The first kick in the recursively defined run is definitionally the update
used by the strict-reference reconstruction budget. This module transports
the numerical entry bound to the fixed-filter premise of the scheduled
capture-or-PL theorem without an additional analytic assumption.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The literal post-kick filter is the filter frozen at post-entry time zero
of the initialized, concrete scheduled run. -/
theorem initializationPostFirstKickFullActualLowFilter_eq_runEntryFilter
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    initializationPostFirstKickFullActualLowFilter target hn etaKick z hmu =
      positiveRidgeLowFilter
        (populationL2TangentOperator
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu) := by
  simp only [initializationPostFirstKickFullActualLowFilter,
    initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
    populationGradientTrajectory, learningRate_zero]

/-- The reconstruction budget yields exactly the entry-filter premise of
`ScheduledMMNNRun.capture_or_populationGradient_pl_of_fixedFilterBudgets`
for the initialized concrete run. -/
theorem InitializationPostFirstKickStrictReferenceCondition.run_entryFilter_le
    {n r M : ℕ} {target : RealTrigPolynomial} {etaKick etaInfinity tau mu : ℝ}
    {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target etaKick M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2) {delta eps residualUpper : ℝ}
    (hdelta : 0 ≤ delta)
    (hparametrix : condition.HasRidgeReconstructionBudget z delta)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target etaKick z‖ ≤
      residualUpper)
    (hscalar : delta * residualUpper ≤ Real.sqrt eps / 32) :
    ‖positiveRidgeLowFilter
        (populationL2TangentOperator
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2
          (initializedPopulationGradientRun target etaKick etaInfinity z).fixed
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          (initializedPopulationGradientRun target etaKick etaInfinity z).target.continuous_eval)‖ ≤
      Real.sqrt eps / 32 := by
  simpa only [initializationPostFirstKickFullActualLowFilter,
    initializationPostFirstKickOutputResidual,
    initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
    populationGradientTrajectory, learningRate_zero] using
    condition.norm_fullActualEntryLowFilter_le hn hz hsmall hdelta hparametrix
      hresidualUpper hscalar

#print axioms InitializationPostFirstKickStrictReferenceCondition.run_entryFilter_le

end

end MMNNTrain
