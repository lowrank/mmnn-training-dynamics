import MMNNTrain.InitializationFullEntryExplicitTailLogDegree

/-!
The full-entry direct-Taylor tail at the manuscript's loss threshold.
This is only a threshold specialization of the explicit scalar certificate:
the coarse full-entry amplitude still gives no `O(log n)` degree-rate claim.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The manuscript-scale loss tolerance used for the deterministic
full-entry direct-Taylor tail. -/
noncomputable def logarithmicTailTolerance (n : ℕ) (zeta : ℝ) : ℝ :=
  (Real.log (n : ℝ)) ^ (-zeta)

/-- The manuscript-scale tolerance is positive once the width exceeds one. -/
theorem logarithmicTailTolerance_pos {n : ℕ} (hn : 1 < n) (zeta : ℝ) :
    0 < logarithmicTailTolerance n zeta := by
  unfold logarithmicTailTolerance
  apply Real.rpow_pos_of_pos
  exact Real.log_pos (by exact_mod_cast hn)

/-- The explicit tail degree at the manuscript-scale loss tolerance. -/
noncomputable def fullEntryDirectTaylorExplicitTailMainThresholdDegree
    (n r : ℕ) (W H zeta : ℝ) : ℕ :=
  fullEntryDirectTaylorExplicitTailLogDegree n r W H (logarithmicTailTolerance n zeta)

/-- The named manuscript-scale degree satisfies the literal explicit
full-entry Cauchy tail certificate. -/
theorem fullEntryDirectTaylorExplicitTailMainThresholdDegree_certificate
    (n r : ℕ) (W H zeta : ℝ) (hn : 1 < n) :
    FullEntryDirectTaylorExplicitTailDegreeCertificate n r W H
      (fullEntryDirectTaylorExplicitTailMainThresholdDegree n r W H zeta)
      (logarithmicTailTolerance n zeta) := by
  simpa only [fullEntryDirectTaylorExplicitTailMainThresholdDegree] using
    fullEntryDirectTaylorExplicitTailLogDegree_certificate n r W H
      (logarithmicTailTolerance n zeta) (logarithmicTailTolerance_pos hn zeta)

/-- On full entry, the manuscript-scale degree bounds the Euclidean
direct-Taylor source error by the manuscript loss tolerance. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_mainThreshold
    {n r : ℕ} (B A W H zeta : ℝ) (hn : 1 < n) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailMainThresholdDegree n r W H zeta)‖ ≤
      logarithmicTailTolerance n zeta := by
  apply fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_logDegree
    B A W H (logarithmicTailTolerance n zeta) (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) hH hW z hz
  exact logarithmicTailTolerance_pos hn zeta

/-- The same manuscript-scale degree bounds the direct-Taylor null source
operator on full entry. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorNull_le_mainThreshold
    {n r : ℕ} (B A W H zeta : ℝ) (hn : 1 < n) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z)
          (fullEntryDirectTaylorExplicitTailMainThresholdDegree n r W H zeta))‖ ≤
      logarithmicTailTolerance n zeta := by
  apply fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorNull_le_of_logDegree
    B A W H (logarithmicTailTolerance n zeta) (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) hH hW z hz
  exact logarithmicTailTolerance_pos hn zeta

end

end MMNNTrain
