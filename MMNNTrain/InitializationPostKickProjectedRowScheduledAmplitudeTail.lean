import MMNNTrain.InitializationPostKickSelfBoundAmplitudeTransport
import MMNNTrain.InitializationProjectedRowNetScheduledScaleBudget

/-!
# Scheduled high-probability motion of the actual amplitude operator

At logarithmic hidden rank, the literal output-amplitude synthesis obeys the
manuscript stopped-ball motion scale with inverse-width failure probability.
The bound is uniform in both the ball center and all parameters in that ball.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

/-- On the manuscript logarithmic-rank schedule, the probability of violating
the actual amplitude-synthesis motion bound anywhere in a trainable ball is
eventually at most `1/n`, for every radius. -/
theorem eventually_initializationPostKickAmplitudeMotionBadEvent_measureReal_le_inv
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ,
        let r := logarithmicHiddenRank R n
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickAmplitudeMotionBadEvent n r ρ) ≤ (n : ℝ)⁻¹ := by
  have hsize := eventually_projectedRowNet_size_condition R
  have hrankPos : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_gt_atTop 0)
  filter_upwards [hsize, hrankPos, eventually_ge_atTop 2] with n hsize hr hn
  intro ρ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact initializationPostKickAmplitudeMotionBadEvent_measureReal_le
    n (logarithmicHiddenRank R n) (by omega) hr ρ (inv_pos.mpr hnpos) hsize

#print axioms eventually_initializationPostKickAmplitudeMotionBadEvent_measureReal_le_inv

end

end MMNNTrain
