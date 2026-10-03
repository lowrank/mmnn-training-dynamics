import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialOuterSineTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterResponseTaylor

/-!
Cosine-response propagation of the full-entry factorial hidden Taylor tail.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The finite candidate for an outer-weight cosine response column, obtained
from the hidden-Taylor outer-phase candidate. -/
def outerWeightCosineHiddenTaylorCandidate {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) (M : ℕ) (x : ℝ) : ℝ :=
  Real.cos (outerPhaseHiddenTaylorCandidate fixed trainable k M x) *
    fixed.outerWeight k i

/-- Each actual outer-weight cosine response differs from its finite
hidden-Taylor phase candidate by one outer-weight factor times the
outer-affine tail. -/
theorem initializationFullEntryFactorialCauchyHiddenGoodEvent_outerWeightCosineFeature_abs_sub_hiddenTaylorCandidate_le
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (k : Fin n) (i : Fin r) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i x -
        outerWeightCosineHiddenTaylorCandidate
          (decodeInitialization z).1 (decodeInitialization z).2 k i M x| ≤
      W * ((r : ℝ) * W *
        (2 * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1))) := by
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz.1
  have hphase :=
    initializationFullEntryFactorialCauchyHiddenGoodEvent_outerPhase_abs_sub_hiddenTaylorCandidates_le
      B A W H hcenter hW hz k M hx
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
