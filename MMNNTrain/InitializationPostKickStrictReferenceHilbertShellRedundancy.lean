import MMNNTrain.InitializationPostKickStrictReferenceHilbertGoodEvent

/-!
# The output source tail is redundant in the Hilbert reference shell

The output source is one coordinate of the full Hilbert source. Thus the
augmented strict-reference shell needs only three distinct tail exclusions.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The output source norm is bounded by the full Hilbert source norm. -/
theorem sourceInitialAmplitudeOutputL2Norm_le_fullHilbert
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeOutputL2Norm e xi ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi‖ := by
  rw [sourceInitialAmplitudeOutputL2Norm_eq]
  change ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi) none‖ ≤ _
  exact PiLp.norm_apply_le _ none

/-- Failure of the output source cap implies failure of the full Hilbert cap. -/
theorem initializationSourceInitialAmplitudeOutputL2NormTailEvent_subset_hilbertTail
    (n r : ℕ) (radius : ℝ) :
    initializationSourceInitialAmplitudeOutputL2NormTailEvent n r radius ⊆
      initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius := by
  intro z hz
  exact hz.trans (sourceInitialAmplitudeOutputL2Norm_le_fullHilbert
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z))

/-- The Hilbert strict-reference shell is exactly the full-entry event with
the complement and full-Hilbert tails removed. -/
theorem initializationPostKickStrictReferenceHilbertGoodEvent_eq_threeWay
    (n r M : ℕ) (B A W H tau fullRadius complementRadius : ℝ) :
    initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius =
      (fullEntryEvent n r B A W H ∩
        (initializationActualStrictComplementSourceTailEvent n r M tau
          complementRadius)ᶜ) ∩
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)ᶜ := by
  ext z
  constructor
  · intro hz
    exact ⟨⟨hz.1.1.1, hz.1.2⟩, hz.2⟩
  · intro hz
    refine ⟨⟨⟨hz.1.1, ?_⟩, hz.1.2⟩, hz.2⟩
    exact fun houtput ↦ hz.2
      (initializationSourceInitialAmplitudeOutputL2NormTailEvent_subset_hilbertTail
        n r fullRadius houtput)

#print axioms initializationPostKickStrictReferenceHilbertGoodEvent_eq_threeWay

end

end MMNNTrain
