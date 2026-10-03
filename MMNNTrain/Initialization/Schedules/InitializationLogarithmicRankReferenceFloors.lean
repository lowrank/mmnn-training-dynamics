import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestCofinalLimit
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestCofinalReferenceLimit
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank

/-!
The deterministic source and target reference determinant floors specialized
to the manuscript polylogarithmic hidden-rank schedule.
-/

namespace MMNNTrain

open Filter

noncomputable section

namespace RealTrigPolynomial

/-- The source five-test population reference has a fixed normalized
determinant floor at the manuscript logarithmic hidden rank. -/
theorem exists_pos_eventually_fivePopulationReference_det_lower_logarithmicRank
    {R : ℝ} (hR : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 5 * d ≤
        (initializationOuterFeatureMatrixFiberFivePopulationReference
          n (logarithmicHiddenRank R n)).det := by
  simpa only using
    exists_pos_eventually_fivePopulationReference_det_lower_of_cofinal
      (fun n ↦ n) (logarithmicHiddenRank R) tendsto_id
      (tendsto_logarithmicHiddenRank_atTop hR)

/-- Positive centered target energy gives a fixed target-reference determinant
floor at the manuscript logarithmic hidden rank. -/
theorem
    exists_pos_eventually_targetBasisTestPopulationReference_det_lower_logarithmicRank
    (target : RealTrigPolynomial) {R : ℝ} (hR : 0 < R)
    (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target n (logarithmicHiddenRank R n)).det := by
  simpa only using
    exists_pos_eventually_targetBasisTestPopulationReference_det_lower_of_centeredTargetL2Energy_pos
      target (fun n ↦ n) (logarithmicHiddenRank R) tendsto_id
      (tendsto_logarithmicHiddenRank_atTop hR) henergy

end RealTrigPolynomial

end

end MMNNTrain
