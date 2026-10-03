import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightMatrixConditionalLaw

/-!
The all-outer-free initialization environment has a canonical raw-coordinate
representative.  It is the environment used by the phase-selector construction:
all outer-weight coordinates are set to zero, while every other coordinate is
preserved exactly.
-/

namespace MMNNTrain

noncomputable section

/-- Lift the complete non-outer-weight environment by setting every outer
weight coordinate to zero. -/
def outerWeightMatrixEnvironmentLift (n r : ℕ)
    (e : (Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    InitializationCoordinate n r → ℝ :=
  fun c => if hc : c ∈ initializationOuterWeightCoordinates n r then 0 else
    e ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩⟩

/-- Restricting the canonical lift recovers its all-outer-free environment. -/
theorem outerWeightMatrixEnvironmentTuple_outerWeightMatrixEnvironmentLift
    {n r : ℕ} (e : (Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    outerWeightMatrixEnvironmentTuple n r (outerWeightMatrixEnvironmentLift n r e) = e := by
  funext c
  have hc : (c : InitializationCoordinate n r) ∉ initializationOuterWeightCoordinates n r :=
    (Finset.mem_sdiff.mp c.2).2
  simp [outerWeightMatrixEnvironmentTuple, outerWeightMatrixEnvironmentLift, hc]

/-- A lift reconstructed from a raw sample agrees with it on every coordinate
outside the complete outer-weight matrix. -/
theorem outerWeightMatrixEnvironmentLift_agreesOffOuterWeightMatrix
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (c : InitializationCoordinate n r)
    (hc : c ∉ initializationOuterWeightCoordinates n r) :
    outerWeightMatrixEnvironmentLift n r (outerWeightMatrixEnvironmentTuple n r z) c = z c := by
  simp [outerWeightMatrixEnvironmentLift, hc, outerWeightMatrixEnvironmentTuple]

/-- The canonical all-outer-free lift is measurable as a finite coordinate map. -/
theorem measurable_outerWeightMatrixEnvironmentLift (n r : ℕ) :
    Measurable (outerWeightMatrixEnvironmentLift n r) := by
  unfold outerWeightMatrixEnvironmentLift
  refine measurable_pi_lambda _ fun c => ?_
  by_cases hc : c ∈ initializationOuterWeightCoordinates n r
  · simp [hc]
  · simp only [dite_eq_right hc]
    let q : (Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) :=
      ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩⟩
    exact measurable_pi_apply q

end

end MMNNTrain
