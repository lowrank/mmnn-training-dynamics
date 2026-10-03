import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorConditionalTail

/-!
Joint continuity of the finite row-linear hidden-Taylor coefficient.

This is the topological counterpart of the existing measurability lemma.  It
will be used to build continuous finite-dimensional anchor witnesses.
-/

namespace MMNNTrain

noncomputable section

/-- The finite row-linear hidden-Taylor coefficient is jointly continuous in
the uniformly initialized fixed block and its row. -/
theorem continuous_uniformFixedBlockHiddenTaylorLinearFunctional
    (n r m : ℕ) :
    Continuous (fun ur : UniformFixedBlock n × (Fin n → ℝ) ↦
      uniformFixedBlockHiddenTaylorLinearFunctional n r ur.1 ur.2 m) := by
  unfold uniformFixedBlockHiddenTaylorLinearFunctional
  apply continuous_finsetSum
  intro j _
  change Continuous (fun ur : UniformFixedBlock n × (Fin n → ℝ) ↦
    ur.2 j * ((2 * ur.1.1 j) ^ m *
      iteratedDeriv m Real.sin (ur.1.2.1 j - ur.1.1 j)))
  refine ((continuous_apply j).comp continuous_snd).mul ?_
  refine ((continuous_const.mul ((continuous_apply j).comp continuous_fst.fst)).pow m).mul ?_
  exact (Real.differentiable_iteratedDeriv_sin m).continuous.comp
    (((continuous_apply j).comp continuous_fst.snd.fst).sub
      ((continuous_apply j).comp continuous_fst.fst))

end

end MMNNTrain
