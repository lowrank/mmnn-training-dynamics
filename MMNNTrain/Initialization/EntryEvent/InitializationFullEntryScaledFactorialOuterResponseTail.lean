import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialOuterResponseTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialOuterPhaseTail

/-!
Sine and cosine-response propagation for the calibrated factorial-Cauchy
hidden event.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The actual outer sine feature has the calibrated hidden-Taylor phase tail. -/
theorem initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_outerFeature_abs_sub_sin_hiddenTaylorCandidates_le
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (k : Fin n) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x -
        Real.sin (outerPhaseHiddenTaylorCandidate
          (decodeInitialization z).1 (decodeInitialization z).2 k M x)| ≤
      (r : ℝ) * W * (L * (2 * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ (M + 1)) := by
  unfold outerFeature
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  exact initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_outerPhase_abs_sub_hiddenTaylorCandidates_le
    B A W H hL hcenter hW hz k M hx

/-- An outer-weight cosine response carries one additional outer-weight factor
times the calibrated phase tail. -/
theorem initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_outerWeightCosineFeature_abs_sub_hiddenTaylorCandidate_le
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (k : Fin n) (i : Fin r) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i x -
        outerWeightCosineHiddenTaylorCandidate
          (decodeInitialization z).1 (decodeInitialization z).2 k i M x| ≤
      W * ((r : ℝ) * W *
        (L * (2 * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ (M + 1))) := by
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz.1
  have hphase :=
    initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_outerPhase_abs_sub_hiddenTaylorCandidates_le
      B A W H hL hcenter hW hz k M hx
  unfold outerWeightCosineFeature outerWeightCosineHiddenTaylorCandidate
  calc
    |Real.cos (outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x) *
        (decodeInitialization z).1.outerWeight k i -
        Real.cos (outerPhaseHiddenTaylorCandidate
          (decodeInitialization z).1 (decodeInitialization z).2 k M x) *
          (decodeInitialization z).1.outerWeight k i| =
        |Real.cos (outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x) -
          Real.cos (outerPhaseHiddenTaylorCandidate
            (decodeInitialization z).1 (decodeInitialization z).2 k M x)| *
          |(decodeInitialization z).1.outerWeight k i| := by
      rw [← sub_mul, abs_mul]
    _ = |(decodeInitialization z).1.outerWeight k i| *
        |Real.cos (outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x) -
          Real.cos (outerPhaseHiddenTaylorCandidate
            (decodeInitialization z).1 (decodeInitialization z).2 k M x)| := by
      ring
    _ ≤ |(decodeInitialization z).1.outerWeight k i| *
        |outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
          outerPhaseHiddenTaylorCandidate
            (decodeInitialization z).1 (decodeInitialization z).2 k M x| := by
      exact mul_le_mul (le_refl _) (Real.abs_cos_sub_cos_le _ _)
        (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := mul_le_mul (houter k i) hphase (abs_nonneg _) hW

end

end MMNNTrain
