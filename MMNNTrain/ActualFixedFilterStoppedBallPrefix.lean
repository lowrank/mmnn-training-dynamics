import MMNNTrain.ActualFixedFilterQuadraticTaylorPrefix
import MMNNTrain.SimultaneousStepNetworkTaylorTrackedBallCap

/-!
# Concrete stopped-ball Taylor forcing in the actual fixed-filter recursion

The row-energy and output-amplitude caps used for stopped-region regularity
now feed directly into the exact simultaneous-GD residual recurrence.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- An actual finite GD prefix has a quadratic fixed-filter Taylor budget
under the concrete stopped-ball geometry and initialized row caps. -/
theorem simultaneousGD_positiveRidgeLowFilter_residual_bound_of_stoppedBallCaps
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (center : TrainableParameters n r)
    (trajectory : ℕ → TrainableParameters n r) (eta : ℕ → ℝ)
    (hn : n ≠ 0)
    (hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient fixed parameters target.eval) eta trajectory)
    {mu : ℝ} (hmu : 0 < mu)
    (hstepNorm : ∀ m, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator fixed trajectory m‖ ≤ 2)
    (j : ℕ) (radius acceptedRadius stepRadius centerOutputCap rowEnergy : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k, |center.outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : ∀ m < j,
      trainableEuclideanDistance center (trajectory m) ≤ acceptedRadius)
    (hcomplete : ∀ m < j,
      trainableEuclideanDistance (trajectory m)
        (simultaneousStep (trajectory m)
          (populationGradient fixed (trajectory m) target.eval) (eta m)) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius) :
    ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
        (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
        (simultaneousGDResidualL2 fixed target trajectory j)‖ ≤
      ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
        (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
        (simultaneousGDResidualL2 fixed target trajectory 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| *
            (2 * ‖simultaneousGDTangentOperator fixed trajectory m -
              simultaneousGDTangentOperator fixed trajectory 0‖ *
                ‖simultaneousGDResidualL2 fixed target trajectory m‖) +
            trackedBallNetworkHessianCap n (centerOutputCap + radius) rowEnergy *
              trainableNormSq
                (populationGradient fixed (trajectory m) target.eval) * eta m ^ 2 / 2) := by
  have hbase := simultaneousGD_positiveRidgeLowFilter_residual_bound_of_stepNorm
    fixed target trajectory eta hn hGD hmu hstepNorm j
  apply hbase.trans
  apply add_le_add (le_refl _)
  apply Finset.sum_le_sum
  intro m hm
  apply add_le_add (le_refl _)
  exact norm_simultaneousStepNetworkTaylorRemainderL2_le_of_trackedBallCaps
    fixed center (trajectory m)
      (populationGradient fixed (trajectory m) target.eval)
      (eta m) radius acceptedRadius stepRadius centerOutputCap rowEnergy
      hradius hcenterCap houtput hrow hstepRadius
      (haccepted m (Finset.mem_range.mp hm))
      (hcomplete m (Finset.mem_range.mp hm)) hmargin

#print axioms simultaneousGD_positiveRidgeLowFilter_residual_bound_of_stoppedBallCaps

end

end MMNNTrain
