import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickResponseMatrixPrimitive

/-!
# Concrete post-kick response and anchored matrix field

The anchored Gaussian response projection is exactly the pairing of the
literal hidden tangent coefficients with a hidden direction.  Thus the
matrix-field estimates used in the manuscript are about the same response
whose change appears in the hidden tangent block, not a surrogate feature.
-/

namespace MMNNTrain

noncomputable section

/-- The initialized Gaussian response projection is the actual hidden
tangent coefficient vector paired with an arbitrary hidden direction. -/
theorem postKickAnchoredResponseProjection_hiddenCurve_eq_hiddenTangentCoefficient_sum
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (u : Fin r → ℝ) (x : ℝ) :
    postKickAnchoredResponseProjection fixed.outerWeight fixed.outerBias
      (hiddenCurve fixed parameters x) u parameters.outputAmplitude =
      ∑ i, u i * hiddenTangentCoefficient fixed parameters i x := by
  unfold postKickAnchoredResponseProjection hiddenTangentCoefficient outerPhase
  calc
    (∑ k, (∑ i, u i * fixed.outerWeight k i) *
        Real.cos (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i * hiddenCurve fixed parameters x i) *
        parameters.outputAmplitude k) =
      ∑ k, ∑ i, (u i * fixed.outerWeight k i) *
        Real.cos (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i * hiddenCurve fixed parameters x i) *
        parameters.outputAmplitude k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i, ∑ k, (u i * fixed.outerWeight k i) *
        Real.cos (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i * hiddenCurve fixed parameters x i) *
        parameters.outputAmplitude k := Finset.sum_comm
    _ = ∑ i, u i * ∑ k, parameters.outputAmplitude k *
        Real.cos (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i * hiddenCurve fixed parameters x i) *
        fixed.outerWeight k i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- The anchored matrix field is the squared outer-row directional phase
velocity with the actual outer sine and output amplitudes. -/
theorem postKickAnchoredMatrixFieldQuadratic_hiddenCurve_eq_outerPhaseVariation
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (x : ℝ) :
    postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias
      (hiddenCurve fixed parameters x)
      (fun i ↦ hiddenDirectionalVariation fixed direction i x)
      parameters.outputAmplitude =
      ∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 2 *
        Real.sin (outerPhase fixed parameters k x) * parameters.outputAmplitude k := by
  unfold postKickAnchoredMatrixFieldQuadratic outerPhaseDirectionalVariation outerPhase
  apply Finset.sum_congr rfl
  intro k _
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms postKickAnchoredResponseProjection_hiddenCurve_eq_hiddenTangentCoefficient_sum
#print axioms postKickAnchoredMatrixFieldQuadratic_hiddenCurve_eq_outerPhaseVariation

end

end MMNNTrain
