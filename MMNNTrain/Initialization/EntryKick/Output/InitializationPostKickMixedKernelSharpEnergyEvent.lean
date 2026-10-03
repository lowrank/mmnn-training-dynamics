import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickOutputBiasCorrectionScheduledTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedKernelAmplitudeCorrection
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickSharpEntryEnergyGoodEvent

/-!
# Sharp entry energy from a mixed-kernel cap

This pathwise bridge replaces the incompatible combined first-kick correction
budget by separate `1/16` bounds for the exact output-bias and amplitude
corrections. A probability estimate for the mixed-kernel cap remains explicit.
-/

namespace MMNNTrain

open Filter Set

noncomputable section

/-- The extra stochastic conditions needed after the existing sharp entry
event: an initial-residual cap and a uniform old--new mixed-kernel cap. -/
def initializationPostKickMixedKernelSharpEnergyEvent
    (target : RealTrigPolynomial) (n r : ℕ) (B W expansion residualCap kappa : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | z ∈ initializationPostKickSharpEntryEnergyGoodEvent target n r B B W B
        (etaKick n r expansion) ∧
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ≤ residualCap ∧
      ∀ x y,
        |postKickMixedCurveEmpiricalCovarianceKernel
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
          (initializationInitialHiddenCurveContinuousMap z)
          (initializationOuterFeatureMatrix n r z) x y| ≤ kappa}

/-- A sharp bias estimate and a calibrated mixed-kernel estimate close the
literal post-entry loss without the old `(n+1)` correction budget. -/
theorem initializedMMNNPostEntryLoss_zero_le_two_of_mem_mixedKernelSharpEnergyEvent
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (B W expansion etaInfinity residualCap kappa : ℝ)
    (htargetBias : B + target.coefficientSum ≤ 9 / 8)
    (hkappa : 0 ≤ kappa)
    (hamplitudeScale :
      |etaKick n r expansion| * (n : ℝ) * kappa * residualCap ≤ 1 / 16)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickMixedKernelSharpEnergyEvent target n r
      B W expansion residualCap kappa)
    (hbias :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16) :
    initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ 2 := by
  have hsharp := hz.1
  have hentry : z ∈ fullEntryEvent n r B B W B := hsharp.1
  have htarget :
      ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8 := by
    have hoffset := target.norm_initialResidualL2Offset_le_fullEntry B B W B z hentry
    have heq : initializationPostFirstKickTargetBiasResidual target z =
        initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target := by
      unfold initializationPostFirstKickTargetBiasResidual initialResidualL2Offset
      rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple]
    rw [heq]
    exact hoffset.trans htargetBias
  have hinitialized :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target
        (etaKick n r expansion) z‖ ≤ 3 / 4 := le_of_not_gt hsharp.2
  have hamplitude :=
    norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_uniform_mixedKernel
      hn target expansion z hkappa hz.2.2
  have hamplitude' :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16 := by
    calc
      _ ≤ |etaKick n r expansion| * (n : ℝ) * kappa *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ := hamplitude
      _ ≤ |etaKick n r expansion| * (n : ℝ) * kappa * residualCap := by
        gcongr
        exact hz.2.1
      _ ≤ 1 / 16 := hamplitudeScale
  apply initializedMMNNPostEntryLoss_zero_le_two_of_component_norms
    target hn (etaKick n r expansion) etaInfinity z htarget hinitialized
  linarith

/-- At logarithmic rank and a fixed polylogarithmic kick, the verified
exact-bias tail removes the bias premise from the pathwise event theorem.
The mixed-kernel and residual-cap probability and scalar calibration are
intentionally left as explicit obligations. -/
theorem eventually_initializedMMNNPostEntryLoss_zero_le_two_of_mem_mixedKernelSharpEnergyEvent
    (target : RealTrigPolynomial) {R D lambda : ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D)
    (residualCap kappa : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      B + target.coefficientSum ≤ 9 / 8 →
      0 ≤ kappa n →
      |etaKick n r expansion| * (n : ℝ) * kappa n * residualCap n ≤ 1 / 16 →
      ∀ etaInfinity z,
        z ∈ initializationPostKickMixedKernelSharpEnergyEvent target n r
          B W expansion (residualCap n) (kappa n) →
        initializedMMNNPostEntryLoss target (etaKick n r expansion)
          etaInfinity z 0 ≤ 2 := by
  have hbias := eventually_fullEntryEvent_norm_outputBiasCorrection_le_one_sixteenth
    target hR hD (lambda := lambda)
  filter_upwards [hbias, eventually_ge_atTop (1 : ℕ)] with n hbias hn
  dsimp only at hbias ⊢
  intro htargetBias hkappa hamplitudeScale etaInfinity z hz
  have hentry : z ∈ fullEntryEvent n (logarithmicHiddenRank R n)
      (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n D))
      (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n D))
      (fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n D))
      (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n D)) := hz.1.1
  exact initializedMMNNPostEntryLoss_zero_le_two_of_mem_mixedKernelSharpEnergyEvent
    target (by omega : n ≠ 0) _ _ _ _ _ _ htargetBias hkappa
    hamplitudeScale hz (hbias z hentry)

#print axioms initializedMMNNPostEntryLoss_zero_le_two_of_mem_mixedKernelSharpEnergyEvent
#print axioms eventually_initializedMMNNPostEntryLoss_zero_le_two_of_mem_mixedKernelSharpEnergyEvent

end

end MMNNTrain
