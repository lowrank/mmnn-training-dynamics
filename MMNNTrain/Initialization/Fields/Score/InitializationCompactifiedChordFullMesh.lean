import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordSectionMesh
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChordEndpointMesh
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChord
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChordZMesh

/-!
The complete deterministic mesh interface for compactified first-kick chords.

It combines the separate endpoint and integration-variable moduli, and passes
the endpoint modulus to the residual-weighted normalized source section.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Under the unit-frequency event, the literal compactified chart has the
explicit `ℓ¹` modulus in both chord endpoints and its integration variable. -/
theorem abs_innerKernelCompactifiedChord_sub_full_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (x y z x' y' z' : ℝ) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x' y' z'| ≤
      |x - x'| + |y - y'| + |z - z'| := by
  calc
    |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x' y' z'| ≤
        |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x' y' z| +
          |innerKernelCompactifiedChord fixed x' y' z -
            innerKernelCompactifiedChord fixed x' y' z'| :=
      abs_sub_le _ _ _
    _ ≤ (|x - x'| + |y - y'|) + |z - z'| :=
      add_le_add
        (abs_innerKernelCompactifiedChord_sub_le_of_abs_innerFrequency_le_one fixed hn x y x' y' z
          hfrequency)
        (abs_innerKernelCompactifiedChord_sub_right_le_of_abs_innerFrequency_le_one
          fixed hn x' y' z z' hfrequency)
    _ = |x - x'| + |y - y'| + |z - z'| := by ring

/-- A residual envelope transfers the full endpoint mesh modulus to the
actual normalized source `L²` section. -/
theorem norm_sub_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le_full_mesh
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x y x' y' : ℝ) (htarget : Continuous target)
    (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (hresidual : ∀ z, |initialResidualOffset e target z| ≤ R) :
    ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget -
        initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x' y' htarget‖ ≤
      R * (|x - x'| + |y - y'|) :=
  norm_sub_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le_of_uniform_modulus
    e target fixed x y x' y' htarget hR (add_nonneg (abs_nonneg _) (abs_nonneg _)) hresidual
    (fun z ↦ abs_innerKernelCompactifiedChord_sub_le_of_abs_innerFrequency_le_one
      fixed hn x y x' y' z hfrequency)

end

end MMNNTrain
