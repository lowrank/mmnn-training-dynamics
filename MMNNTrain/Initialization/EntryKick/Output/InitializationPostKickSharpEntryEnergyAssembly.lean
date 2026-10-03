import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualResidualStrictSourceSplit
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryPostEntryEnergy

/-!
# Sharp post-kick entry-energy assembly

This is the deterministic final step of the manuscript's sharp entry-energy
argument.  It keeps the initialized field estimate separate from the two
small exact update corrections, and therefore does not pay the coarse
first-kick curvature condition.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The literal post-kick residual is the target/bias part plus the initialized
field evaluated on the new hidden curve, minus the two exact output-block
corrections. -/
theorem initializationPostFirstKickOutputResidual_eq_energySplit
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickOutputResidual target eta z =
      initializationPostFirstKickTargetBiasResidual target z +
        initializationPostFirstKickOutputInitialAmplitudeField target eta z -
          initializationPostFirstKickOutputBiasCorrection target eta z -
            initializationPostFirstKickOutputAmplitudeCorrection target eta z := by
  unfold initializationPostFirstKickOutputResidual
  rw [residualL2_populationGradientStep_outputBlock_split_expanded]
  rw [← initializationPostFirstKickOutputInitialAmplitudeField_eq_synthesis
    target hn eta z]
  unfold initializationPostFirstKickTargetBiasResidual
    initializationPostFirstKickOutputBiasCorrection
    initializationPostFirstKickOutputAmplitudeCorrection
  abel

/-- The four numerical bounds in the manuscript imply the absolute entry
energy cap `2`.  The stochastic work is exactly to supply the three displayed
component estimates on one measurable good event. -/
theorem initializationPostFirstKickOutputResidual_norm_le_two_of_component_norms
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (etaKick : ℝ) (z : InitializationCoordinate n r → ℝ)
    (htargetBias :
      ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8)
    (hinitialized :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target etaKick z‖ ≤ 3 / 4)
    (hcorrections :
      ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ ≤ 1 / 8) :
    ‖initializationPostFirstKickOutputResidual target etaKick z‖ ≤ 2 := by
  let e := initializationPostFirstKickOutputResidual target etaKick z
  have heq : e =
      initializationPostFirstKickTargetBiasResidual target z +
        initializationPostFirstKickOutputInitialAmplitudeField target etaKick z -
          initializationPostFirstKickOutputBiasCorrection target etaKick z -
            initializationPostFirstKickOutputAmplitudeCorrection target etaKick z := by
    exact initializationPostFirstKickOutputResidual_eq_energySplit
      target hn etaKick z
  have hnorm : ‖e‖ ≤ 2 := by
    rw [heq]
    calc
      ‖initializationPostFirstKickTargetBiasResidual target z +
          initializationPostFirstKickOutputInitialAmplitudeField target etaKick z -
            initializationPostFirstKickOutputBiasCorrection target etaKick z -
              initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ ≤
          ‖initializationPostFirstKickTargetBiasResidual target z‖ +
            ‖initializationPostFirstKickOutputInitialAmplitudeField target etaKick z‖ +
              ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
                ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ := by
        calc
          _ ≤ ‖initializationPostFirstKickTargetBiasResidual target z +
                initializationPostFirstKickOutputInitialAmplitudeField target etaKick z -
                  initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
                ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ :=
            norm_sub_le _ _
          _ ≤ (‖initializationPostFirstKickTargetBiasResidual target z +
                  initializationPostFirstKickOutputInitialAmplitudeField target etaKick z‖ +
                ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖) +
                ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ := by
            gcongr
            exact norm_sub_le _ _
          _ ≤ _ := by
            gcongr
            exact norm_add_le _ _
      _ ≤ 2 := by linarith
  exact hnorm

/-- The four numerical bounds in the manuscript imply the absolute entry
energy cap `2`.  The stochastic work is exactly to supply the three displayed
component estimates on one measurable good event. -/
theorem initializedMMNNPostEntryLoss_zero_le_two_of_component_norms
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    (htargetBias :
      ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8)
    (hinitialized :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target etaKick z‖ ≤ 3 / 4)
    (hcorrections :
      ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ ≤ 1 / 8) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ 2 := by
  have hnorm := initializationPostFirstKickOutputResidual_norm_le_two_of_component_norms
    target hn etaKick z htargetBias hinitialized hcorrections
  let e := initializationPostFirstKickOutputResidual target etaKick z
  have he_nonneg : 0 ≤ ‖e‖ := norm_nonneg _
  have he_sq : ‖e‖ ^ 2 ≤ 4 := by nlinarith
  have hloss : ‖e‖ ^ 2 = 2 *
      populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) etaKick)
        target.eval := by
    dsimp only [e, initializationPostFirstKickOutputResidual]
    rw [← real_inner_self_eq_norm_sq]
    exact residualL2_inner_self_eq_two_populationLoss _ _ target.continuous_eval
  simp only [initializedMMNNPostEntryLoss, initializedPopulationGradientRun,
    ScheduledMMNNRun.postEntryLossTrace, ScheduledMMNNRun.lossTrace,
    populationLossTrace, exactPopulationGradientRun, concreteScheduledMMNNRun,
    populationGradientTrajectory, learningRate_zero, zero_add]
  nlinarith [he_sq]

end

#print axioms initializationPostFirstKickOutputResidual_norm_le_two_of_component_norms
#print axioms initializedMMNNPostEntryLoss_zero_le_two_of_component_norms

end MMNNTrain
