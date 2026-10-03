import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryPostEntryBallBridge
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryStaticCurvatureSchedule
import MMNNTrain.Dynamics.Interfaces.InitializedMainTheorem
import MMNNTrain.Model.Target.TargetCenteredEnergyCoefficient

/-!
The full-entry initial loss envelope transfers through a scalar-certified first
kick to a concrete post-entry energy cap.
-/

namespace MMNNTrain

noncomputable section

/-- The full-entry loss cap used as the canonical post-entry energy budget. -/
def fullEntryPostEntryEnergyCap (target : RealTrigPolynomial) (n : ℕ) (B A : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (B + (n : ℝ) * A + target.coefficientSum) ^ 2

/-- Positive centered target energy makes the canonical full-entry energy cap
strictly positive for every nonnegative entry envelope. -/
theorem fullEntryPostEntryEnergyCap_pos_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (n : ℕ) (B A : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (henergy : 0 < target.centeredTargetL2Energy) :
    0 < fullEntryPostEntryEnergyCap target n B A := by
  rcases target.exists_nonzero_positiveCoefficient_of_centeredTargetL2Energy_pos henergy with
    ⟨k, hcos | hsin⟩
  · have hcosSum : 0 < ∑ j, ‖target.cosine j‖ := by
      exact Finset.sum_pos' (fun j _ ↦ norm_nonneg (target.cosine j))
        ⟨k.succ, Finset.mem_univ _, norm_pos_iff.mpr hcos⟩
    have hcoeff : 0 < target.coefficientSum := by
      unfold RealTrigPolynomial.coefficientSum
      exact add_pos_of_pos_of_nonneg hcosSum
        (Finset.sum_nonneg fun j _ ↦ norm_nonneg (target.sine j))
    unfold fullEntryPostEntryEnergyCap
    have hbase : 0 < B + (n : ℝ) * A + target.coefficientSum := by
      positivity
    exact mul_pos (by norm_num) (sq_pos_of_pos hbase)
  · have hsineSum : 0 < ∑ j, ‖target.sine j‖ := by
      exact Finset.sum_pos' (fun j _ ↦ norm_nonneg (target.sine j))
        ⟨k, Finset.mem_univ _, norm_pos_iff.mpr hsin⟩
    have hcoeff : 0 < target.coefficientSum := by
      unfold RealTrigPolynomial.coefficientSum
      exact add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ ↦ norm_nonneg (target.cosine j)) hsineSum
    unfold fullEntryPostEntryEnergyCap
    have hbase : 0 < B + (n : ℝ) * A + target.coefficientSum := by
      positivity
    exact mul_pos (by norm_num) (sq_pos_of_pos hbase)

/-- Full entry and scalar first-kick curvature stability bound the actual
post-entry loss by the deterministic full-entry energy cap. -/
theorem fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hstable : etaKick * fullEntryCandidateCurvatureCap target n r B A W etaKick ≤ 1) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
      fullEntryPostEntryEnergyCap target n B A := by
  have hetaKick : 0 ≤ etaKick := hInfinity.le.trans hKick.le
  have hdescent := fullEntryEvent_populationGradientStep_le_half_of_staticQuadraticSchedule
    target B A W H etaKick hB hA hW z hz hetaKick hstable
  have hdecrement : 0 ≤ etaKick / 2 *
      trainableNormSq (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval) := by
    exact mul_nonneg (div_nonneg hetaKick (by norm_num)) (trainableNormSq_nonneg _)
  calc
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 =
        populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            etaKick)
          target.eval := by
              simp only [initializedMMNNPostEntryLoss, initializedPopulationGradientRun,
              ScheduledMMNNRun.postEntryLossTrace, ScheduledMMNNRun.lossTrace,
              populationLossTrace, exactPopulationGradientRun, concreteScheduledMMNNRun,
              populationGradientTrajectory, learningRate_zero, zero_add]
    _ ≤ populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval :=
      hdescent.trans (sub_le_self _ hdecrement)
    _ ≤ fullEntryPostEntryEnergyCap target n B A := by
      simpa only [fullEntryPostEntryEnergyCap] using
        fullEntryEvent_decoded_populationLoss_le target B A W H hB hA z hz

end

end MMNNTrain
