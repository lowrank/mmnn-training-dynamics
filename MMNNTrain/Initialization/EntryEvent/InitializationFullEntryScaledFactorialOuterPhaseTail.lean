import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenTaylorOuterPhaseTransfer
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialHiddenUniformTail

/-!
The calibrated factorial-Cauchy hidden tail propagates to the outer affine
phase through the common event-independent finite-row transfer.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- On the calibrated factorial-Cauchy good event, every outer phase is close
to its hidden Taylor candidate with the explicit common amplitude `L`. -/
theorem initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_outerPhase_abs_sub_hiddenTaylorCandidates_le
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (k : Fin n) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
        outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
          (decodeInitialization z).2 k M x| ≤
      (r : ℝ) * W * (L * (2 * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ (M + 1)) := by
  apply outerPhase_abs_sub_hiddenTaylorCandidate_le_of_uniform_hidden_bound
    (decodeInitialization z).1 (decodeInitialization z).2 W
      (L * (2 * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ (M + 1)) hW
  · exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz.1
  · intro i
    exact initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le_uniform
      B A W H hL hcenter hz i M hx

end

end MMNNTrain
