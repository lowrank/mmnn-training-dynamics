import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockCompactifiedChordUniformHoeffding
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeEnergy

/-!
Convert the uniform initialized compactified-chord event into the deterministic
section approximation used by the weighted frozen-Gram comparison.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Outside the uniform source-tail event, the literal non-amplitude section
is uniformly close to its limiting compactified section. -/
theorem abs_nonAmplitudeEnvironmentCompactifiedChordSection_sub_limit_le_of_not_mem
    {n r N : ℕ} (x y epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hgood : z ∉ initializationCompactifiedChordSourceUniformTailEvent n r N x y epsilon)
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    |nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z) s -
        uniformSineFeatureLimitCompactifiedChordSection x y s| ≤
      epsilon + 4 / (N : ℝ) := by
  have hraw :
      |innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r z)) x y s -
        uniformSineFeatureLimitCompactifiedChordSection x y s| <
      epsilon + 4 / (N : ℝ) := by
    by_contra h
    apply hgood
    exact ⟨s, hs, le_of_not_gt h⟩
  have hsection :
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z) =
        innerKernelCompactifiedChord (decodeInitialization z).1 x y := by
    unfold nonAmplitudeEnvironmentCompactifiedChordSection
    rw [← outerWeightMatrixEnvironmentCompactifiedChordSection_eq_nonAmplitudeEnvironmentLift
      x y z]
    exact outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y z
  rw [hsection]
  exact hraw.le

end

end MMNNTrain
