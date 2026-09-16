import MMNNTrain.InitializationConstantModeDirectTail
import MMNNTrain.InitializationNearIdentityFiveReferenceTailParameters

/-!
Positive scalar calibration for the direct constant-mode covariance tail.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The existing compactified reference-mesh selector also makes the direct
Gaussian-chord lower level positive. -/
theorem exists_constantCovarianceDirectTail_positiveLevel
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (threshold : ℝ) :
    ∃ N : ℕ, ∃ tau : ℝ, 0 < N ∧ 0 ≤ tau ∧
      0 < uniformFixedBlockGaussianChordHighTailLevel r threshold -
        initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau := by
  let level : ℝ := uniformFixedBlockGaussianChordHighTailLevel r threshold
  have hlevel : 0 < level := by
    dsimp only [level, uniformFixedBlockGaussianChordHighTailLevel]
    positivity
  obtain ⟨N, tau, hN, htau, href⟩ :=
    exists_initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTail_meshExcess_lt
      (Nat.pos_of_ne_zero hn) hr hlevel
  let mesh : ℝ := initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau
  let referenceMesh : ℝ :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r N tau
  change referenceMesh < level at href
  have henergy : 0 ≤ 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
    positivity
  have hmesh : 2 * mesh ≤ referenceMesh := by
    dsimp only [mesh, referenceMesh]
    unfold initializationOuterFeatureMatrixFiberGaussianChordMeshExcess
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    linarith
  refine ⟨N, tau, hN, htau, ?_⟩
  change 0 < level - mesh
  nlinarith

/-- Half of the positive direct level leaves an explicit positive centered
entry-deviation allowance and a positive covariance coefficient. -/
theorem exists_constantCovarianceDirectTail_positiveParameters
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (threshold : ℝ) :
    ∃ N : ℕ, ∃ tau epsilon lambda : ℝ, 0 < N ∧ 0 ≤ tau ∧ 0 < epsilon ∧ 0 < lambda ∧
      (n : ℝ) * lambda =
        (n : ℝ) * (uniformFixedBlockGaussianChordHighTailLevel r threshold -
          initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau) - epsilon := by
  obtain ⟨N, tau, hN, htau, hlevel⟩ :=
    exists_constantCovarianceDirectTail_positiveLevel hn hr threshold
  let level : ℝ := uniformFixedBlockGaussianChordHighTailLevel r threshold -
    initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨N, tau, (n : ℝ) * level / 2, level / 2, hN, htau, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · dsimp only [level]
    ring

end

end MMNNTrain
