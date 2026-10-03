import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateTrace

/-!
# Half-rank normal complement for the frozen Taylor phase

The same rank separation used by the normal-coordinate atlas leaves at least
half the hidden-row directions in the orthogonal complement. This is the
dimension input for a rank-dimensional Gaussian lower tail.
-/

namespace MMNNTrain

noncomputable section

/-- Under the frozen Taylor rank separation, at least half the output space
remains after projection away from the hidden Taylor phase. -/
theorem hiddenTaylorNormalComplement_two_finrank_ge
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (hrank : 2 * (M + 3) < r) :
    r ≤ 2 * Module.finrank ℝ
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)ᗮ := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  have hphase : Module.finrank ℝ V ≤ M + 1 :=
    finrank_outerWeightMatrixEnvironmentHiddenTaylorSubspace_le n r M e
  have hnormal : r - (M + 1) ≤ Module.finrank ℝ Vᗮ :=
    finrank_orthogonal_ge_sub_of_finrank_le r (M + 1) V hphase
  change r ≤ 2 * Module.finrank ℝ Vᗮ
  omega

#print axioms hiddenTaylorNormalComplement_two_finrank_ge

end

end MMNNTrain
