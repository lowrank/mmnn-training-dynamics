import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordFullMesh
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryBounds

/-!
The full-entry specialization of the compactified first-kick section mesh.

The amplitude-free residual has the sharper envelope `B + T`, where `T` is a
supremum bound supplied for the target.  This is distinct from the full
residual envelope, which also pays for the random output-amplitude block.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On full entry, the amplitude-free initial residual is bounded by the
output-bias threshold plus a supplied pointwise target envelope. -/
theorem fullEntryEvent_abs_initialResidualOffset_le_target_envelope
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (target : ℝ → ℝ) {T : ℝ}
    (htarget : ∀ x, |target x| ≤ T) (x : ℝ) :
    |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target x| ≤ B + T := by
  rw [initialResidualOffset, initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple]
  calc
    |(decodeInitialization z).2.outputBias - target x| ≤
        |(decodeInitialization z).2.outputBias - 0| + |0 - target x| :=
      abs_sub_le _ _ _
    _ = |(decodeInitialization z).2.outputBias| + |target x| := by simp
    _ ≤ B + T := add_le_add
      (fullEntryEvent_decoded_outputBlock_bounds B A W H z hz).1 (htarget x)

/-- On full entry, the complete compactified-chord source section has the
explicit endpoint mesh modulus `(B + T) (|x-x'| + |y-y'|)`.  The sole target
input is a pointwise envelope `T`; no probability estimate is used here. -/
theorem fullEntryEvent_norm_sub_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (target : ℝ → ℝ) {T : ℝ}
    (htarget : Continuous target) (htargetBound : ∀ u, |target u| ≤ T) (hn : 0 < n)
    (x y x' y' : ℝ) :
    ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2
        (nonAmplitudeEnvironmentTuple n r z) target (decodeInitialization z).1 x y htarget -
      initialHiddenKickResidualWeightedCompactifiedChordSectionL2
        (nonAmplitudeEnvironmentTuple n r z) target (decodeInitialization z).1 x' y' htarget‖ ≤
      (B + T) * (|x - x'| + |y - y'|) := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have hB : 0 ≤ B := (abs_nonneg (decodeInitialization z).2.outputBias).trans houtput.1
  have hT : 0 ≤ T := (abs_nonneg (target 0)).trans (htargetBound 0)
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    intro j
    exact abs_le.mpr ((fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock
      B A W H z hz).1 j)
  exact norm_sub_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le_full_mesh
    (nonAmplitudeEnvironmentTuple n r z) target (decodeInitialization z).1 x y x' y' htarget hn
    hfrequency (add_nonneg hB hT)
    (fun u ↦ fullEntryEvent_abs_initialResidualOffset_le_target_envelope
      B A W H z hz target htargetBound u)

end

end MMNNTrain
