import MMNNTrain.Initialization.Covariance.InitializationOuterBiasVectorConditionalLaw

/-!
The complete non-bias initialization environment has a canonical raw-coordinate
representative.  It is the base point for phase-only conditional fibers.
-/

namespace MMNNTrain

noncomputable section

/-- Lift the complete non-bias environment by setting every outer-bias
coordinate to zero. -/
def outerBiasVectorEnvironmentLift (n r : ℕ)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    InitializationCoordinate n r → ℝ :=
  fun c ↦ if hc : c ∈ initializationOuterBiasCoordinates n r then 0 else
    e ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩⟩

/-- Restricting the canonical lift recovers its complete non-bias environment. -/
theorem outerBiasVectorEnvironmentTuple_outerBiasVectorEnvironmentLift
    {n r : ℕ} (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    outerBiasVectorEnvironmentTuple n r (outerBiasVectorEnvironmentLift n r e) = e := by
  funext c
  have hc : (c : InitializationCoordinate n r) ∉ initializationOuterBiasCoordinates n r :=
    (Finset.mem_sdiff.mp c.2).2
  simp [outerBiasVectorEnvironmentTuple, outerBiasVectorEnvironmentLift, hc]

/-- A lift reconstructed from a raw sample agrees with it on every coordinate
outside the complete outer-bias vector. -/
theorem outerBiasVectorEnvironmentLift_agreesOffOuterBiasVector
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (c : InitializationCoordinate n r)
    (hc : c ∉ initializationOuterBiasCoordinates n r) :
    outerBiasVectorEnvironmentLift n r (outerBiasVectorEnvironmentTuple n r z) c = z c := by
  simp [outerBiasVectorEnvironmentLift, hc, outerBiasVectorEnvironmentTuple]

/-- The canonical non-bias lift is measurable as a finite coordinate map. -/
theorem measurable_outerBiasVectorEnvironmentLift (n r : ℕ) :
    Measurable (outerBiasVectorEnvironmentLift n r) := by
  unfold outerBiasVectorEnvironmentLift
  refine measurable_pi_lambda _ fun c ↦ ?_
  by_cases hc : c ∈ initializationOuterBiasCoordinates n r
  · simp [hc]
  · simp only [dite_eq_right hc]
    let q : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) :=
      ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩⟩
    exact measurable_pi_apply q

end

end MMNNTrain
