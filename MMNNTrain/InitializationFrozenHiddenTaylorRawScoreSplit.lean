import MMNNTrain.InitializationFrozenHiddenTaylorParametricNormalAction
import MMNNTrain.InitializationFrozenHiddenTaylorRawScore

/-!
The raw finite hidden-Taylor score split into its exposed tangential part and
the phase-dependent normal action.  This is the deterministic bridge that
places the latter conditional-law variable inside the existing candidate
score; no lower bound is asserted.
-/

namespace MMNNTrain

noncomputable section

/-- At a raw initialization sample, the finite hidden-Taylor candidate score
is its tangential score plus the measurable normal action driven by the
phase-exposed normal outer matrix. -/
theorem initializationFullEntryHiddenTaylorKickScore_eq_tangential_add_parametricNormalAction
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target v : ℝ → ℝ}
    (htarget : Continuous target) (hv : Continuous v) (M : ℕ) (i : Fin r) :
    initializationFullEntryHiddenTaylorKickScore z target v M i =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore n r M
        (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst
        target v (fun j ↦ if j = i then 1 else 0) +
      outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalAction n r M target v
        (fun j ↦ if j = i then 1 else 0)
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd) := by
  have hfst :
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst =
        fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r z)).mulVec
          (initializationOuterWeightMatrix n r z l) := by
    rfl
  have hsnd :
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd =
        fun l => (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M
          (outerWeightMatrixEnvironmentTuple n r z)).mulVec
          (initializationOuterWeightMatrix n r z l) := by
    rfl
  rw [initializationFullEntryHiddenTaylorKickScore_eq_frozenHiddenTaylorScore]
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorScore_eq_projected_add_normal_action
    n r M (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
    htarget hv]
  rw [← hfst, ← hsnd]
  rfl

end

end MMNNTrain
