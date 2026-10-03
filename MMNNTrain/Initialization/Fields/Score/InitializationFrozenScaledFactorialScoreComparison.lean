import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScoreCandidateBounds
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScoreComparisonGeneric
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScaledFactorialScoreTailBounds

/-!
The calibrated factorial-Cauchy event transfers to the exact frozen score by
the generic two-factor integral comparison, without duplicating that argument.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the calibrated full-entry hidden event, an exact hidden-kick score is
close to its finite Taylor candidate with the rescaled geometric phase tail. -/
theorem abs_initialHiddenKickScore_sub_scaledFactorialHiddenTaylorCandidate_le
    {n r : ℕ} (B A W H R V : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) (target v : ℝ → ℝ) (i : Fin r)
    (hresidual : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ y ∈ Icc (-1 : ℝ) 1, |v y| ≤ V)
    (hactual : Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
          (initializationOutputAmplitudeVector n r z)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
          (initializationOutputAmplitudeVector n r z) * v y)
      normalizedIntervalMeasure)
    (hcandidate : Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
        initializationFullEntryHiddenTaylorResponseCandidate z M i y * v y)
      normalizedIntervalMeasure) :
    |initialHiddenKickScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) v i -
      initializationFullEntryHiddenTaylorKickScore z target v M i| ≤
      initializationScoreComparisonErrorOfTail
        (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
        (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) := by
  let amp : ℝ := ∑ k, |(decodeInitialization z).2.outputAmplitude k|
  let ε : ℝ := initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M
  have hamp : 0 ≤ amp := by
    dsimp only [amp]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hLnonneg : 0 ≤ L := le_trans (by norm_num) hL
  have hcenterNonneg : 0 ≤ ((n : ℝ) + 1) * H := le_trans (by norm_num) hcenter
  have hbase : 0 ≤ initializationFullEntryHiddenTaylorPhaseTail n r W H M := by
    unfold initializationFullEntryHiddenTaylorPhaseTail
    positivity
  have hε : 0 ≤ ε := by
    dsimp only [ε, initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail]
    exact mul_nonneg hLnonneg hbase
  have houtput : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
          (initializationOutputAmplitudeVector n r z) -
        initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y| ≤ amp * ε := by
    intro y hy
    simpa only [amp, ε] using
      abs_initialOutputAmplitudeLinearMap_sub_scaledFactorialHiddenTaylorCandidate_le
        B A W H hL hcenter hW hz M hy
  have hresponse : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
          (initializationOutputAmplitudeVector n r z) -
        initializationFullEntryHiddenTaylorResponseCandidate z M i y| ≤ amp * W * ε := by
    intro y hy
    simpa only [amp, ε] using
      abs_initialHiddenResponseLinearMap_sub_scaledFactorialHiddenTaylorCandidate_le
        B A W H hL hcenter hW hz M i hy
  have hcandidateOutput : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y| ≤ amp := by
    intro y _
    simpa only [amp] using
      initializationFullEntryHiddenTaylorOutputAmplitudeCandidate_abs_le_sum_abs z M y
  have hcandidateResponse : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initializationFullEntryHiddenTaylorResponseCandidate z M i y| ≤ amp * W := by
    intro y _
    simpa only [amp] using
      fullEntryEvent_initializationFullEntryHiddenTaylorResponseCandidate_abs_le_sum_abs_mul
        B A W H hz.1 i M y
  simpa only [amp, ε] using
    abs_initialHiddenKickScore_sub_hiddenTaylorCandidate_le_of_tail_bounds
      R V amp W ε hamp hW hε hR M target v i houtput hresponse hcandidateOutput
        hcandidateResponse hresidual hsection hactual hcandidate

end

end MMNNTrain
