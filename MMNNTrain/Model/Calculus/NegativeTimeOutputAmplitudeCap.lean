import MMNNTrain.Model.Network.GradientInterface

/-!
Coordinatewise output-amplitude control along a negative-time affine parameter
segment.  These deterministic estimates do not impose a trajectory or a
gradient bound.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Every output-amplitude coordinate is affine along `parameterPerturb`. -/
theorem parameterPerturb_outputAmplitude {n r : ℕ}
    (parameters direction : TrainableParameters n r) (t : ℝ) (k : Fin n) :
    (parameterPerturb parameters direction t).outputAmplitude k =
      parameters.outputAmplitude k + t * direction.outputAmplitude k := by
  simp only [parameterPerturb, simultaneousStep_outputAmplitude]
  ring

/-- An output-amplitude coordinate on an affine parameter line is controlled
by its initial magnitude and the absolute time times its directional magnitude. -/
theorem abs_parameterPerturb_outputAmplitude_le_of_abs_time_le {n r : ℕ}
    (parameters direction : TrainableParameters n r) (t eta : ℝ) (k : Fin n)
    (ht : |t| ≤ eta) :
    |(parameterPerturb parameters direction t).outputAmplitude k| ≤
      |parameters.outputAmplitude k| + eta * |direction.outputAmplitude k| := by
  rw [parameterPerturb_outputAmplitude]
  calc
    |parameters.outputAmplitude k + t * direction.outputAmplitude k| ≤
        |parameters.outputAmplitude k| + |t * direction.outputAmplitude k| :=
      abs_add_le _ _
    _ = |parameters.outputAmplitude k| + |t| * |direction.outputAmplitude k| := by
      rw [abs_mul]
    _ ≤ |parameters.outputAmplitude k| + eta * |direction.outputAmplitude k| := by
      gcongr

/-- On the true GD Taylor interval `[-eta, 0]`, each output-amplitude
coordinate has the corresponding negative-time affine cap. -/
theorem abs_parameterPerturb_outputAmplitude_le_on_negTimeSegment {n r : ℕ}
    (parameters direction : TrainableParameters n r) (eta t : ℝ) (heta : 0 ≤ eta)
    (ht : t ∈ Icc (-eta) 0) (k : Fin n) :
    |(parameterPerturb parameters direction t).outputAmplitude k| ≤
      |parameters.outputAmplitude k| + eta * |direction.outputAmplitude k| := by
  apply abs_parameterPerturb_outputAmplitude_le_of_abs_time_le
  exact abs_le.2 ⟨ht.1, ht.2.trans heta⟩

/-- Uniform coordinate bounds at the base point and in the direction give a
uniform output-amplitude cap over the negative-time affine segment. -/
theorem abs_parameterPerturb_outputAmplitude_le_on_negTimeSegment_of_bounds {n r : ℕ}
    (parameters direction : TrainableParameters n r) (A D eta t : ℝ)
    (hA : ∀ k, |parameters.outputAmplitude k| ≤ A)
    (hD : ∀ k, |direction.outputAmplitude k| ≤ D) (heta : 0 ≤ eta)
    (ht : t ∈ Icc (-eta) 0) (k : Fin n) :
    |(parameterPerturb parameters direction t).outputAmplitude k| ≤ A + eta * D := by
  calc
    |(parameterPerturb parameters direction t).outputAmplitude k| ≤
        |parameters.outputAmplitude k| + eta * |direction.outputAmplitude k| :=
      abs_parameterPerturb_outputAmplitude_le_on_negTimeSegment parameters direction eta t heta ht k
    _ ≤ A + eta * D :=
      add_le_add (hA k) (mul_le_mul_of_nonneg_left (hD k) heta)

end

end MMNNTrain
