import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetFrozenScoreIdentification
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCompressedScore

/-!
# Frozen score split with the concrete sampled chord field

The abstract normal-action term in the frozen projected-score decomposition
is the zeroth sampled chord jet driven by the original outer-weight matrix.
-/

namespace MMNNTrain

noncomputable section

/-- Flattening and then taking the selected normal projection gives the
same rowwise normal matrix as the frozen-score decomposition. -/
theorem outerWeightNormalFlatMap_coordinates_eq_normalMatrix
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) :
    outerWeightNormalFlatMap n r M e (outerWeightMatrixEuclideanCoordinates n r A) =
      fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix
        n r M e).mulVec (A k) := by
  funext k i
  unfold outerWeightNormalFlatMap
  change (∑ j : Fin r,
    outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e i j * A k j) =
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec (A k) i
  rw [Matrix.mulVec, dotProduct]

/-- At each compactified chord endpoint pair and output coordinate, the
frozen candidate score is its tangential part plus the sampled normal chart
field. -/
theorem frozenHiddenTaylorScore_compactifiedChord_eq_tangential_add_sampledNormal
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target)
    (u v : ℝ) (i : Fin r) :
    let T : Fin n → Fin r → ℝ := fun k ↦
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A k)
    let b : Fin r → ℝ := (EuclideanSpace.equiv (Fin r) ℝ)
      (EuclideanSpace.basisFun (Fin r) ℝ i)
    outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target
      (outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e) b =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore n r M e T T target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e) b +
      frozenChordSampledNormalJet (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
        e T target (outerWeightMatrixEuclideanCoordinates n r A) i 0 (u, v) := by
  intro T b
  let vtest := outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e
  have hv : Continuous vtest :=
    continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorScore_eq_projected_add_normal_action
    n r M e A htarget hv b]
  congr 1
  rw [← outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_action_apply_of_continuous
    n r M e T
      (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix
        n r M e).mulVec (A k)) htarget hv b]
  rw [← outerWeightNormalFlatMap_coordinates_eq_normalMatrix n r M e A]
  exact (frozenChordSampledNormalJet_zero_eq_frozenNormalScore (M := M)
    e T target htarget (outerWeightMatrixEuclideanCoordinates n r A) i u v).symm

#print axioms outerWeightNormalFlatMap_coordinates_eq_normalMatrix
#print axioms frozenHiddenTaylorScore_compactifiedChord_eq_tangential_add_sampledNormal

end

end MMNNTrain
