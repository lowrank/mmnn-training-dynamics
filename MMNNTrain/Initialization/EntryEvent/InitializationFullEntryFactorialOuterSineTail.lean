import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialOuterPhaseTail

/-!
Sine-Lipschitz transfer of the full-entry factorial hidden Taylor tail from
the outer affine phase to the actual outer feature.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The finite outer affine candidate obtained by replacing every hidden
coordinate with its source Taylor polynomial. -/
def outerPhaseHiddenTaylorCandidate {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (M : ℕ) (x : ℝ) : ℝ :=
  fixed.outerBias k + ∑ i, fixed.outerWeight k i *
    sourcePolynomialTest
      (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M) x

/-- The actual outer sine feature differs from the sine of the finite hidden
Taylor candidate by the same outer-affine error, since sine is 1-Lipschitz. -/
theorem initializationFullEntryFactorialCauchyHiddenGoodEvent_outerFeature_abs_sub_sin_hiddenTaylorCandidates_le
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (k : Fin n) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x -
        Real.sin (outerPhaseHiddenTaylorCandidate
          (decodeInitialization z).1 (decodeInitialization z).2 k M x)| ≤
      (r : ℝ) * W *
        (2 * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1)) := by
  unfold outerFeature
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  simpa only [outerPhaseHiddenTaylorCandidate] using
    initializationFullEntryFactorialCauchyHiddenGoodEvent_outerPhase_abs_sub_hiddenTaylorCandidates_le
      B A W H hcenter hW hz k M hx

end

end MMNNTrain
