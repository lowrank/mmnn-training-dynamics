import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenWeightRowsQuadraticChernoff
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordQuadraticProfile

/-!
Fixed-block conditional Chernoff tails for initialized hidden-coordinate
chord energy.

This transports the raw independent-hidden-row lower tail through the exact
conditional hidden-chord kernel.  It is pointwise in the uniform fixed block
and does not supply a source-uniform mesh or covariance conclusion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- At every fixed uniform block, the squared energy of the initialized hidden
coordinate chord vector has the exact Gaussian Chernoff lower tail. -/
theorem uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel_sq_measureReal_le_chernoff
    (n r : ℕ) (x y threshold c : ℝ) (hc : 0 ≤ c) (u : UniformFixedBlock n) :
    (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u).real
      {v | ∑ i, (v i) ^ 2 ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        ∏ _ : Fin r, (Real.sqrt (1 + c *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
  let a : Fin n → ℝ := fun j ↦
    Real.sin (u.1 j * x + u.2.1 j) - Real.sin (u.1 j * y + u.2.1 j)
  have hvectorMeas : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      uniformFixedBlockHiddenCoordinateChordVector n r x y
        (u, initializationHiddenWeightMatrix n r z)) :=
    (measurable_uniformFixedBlockHiddenCoordinateChordVector n r x y).comp
      (measurable_const.prodMk (measurable_initializationHiddenWeightMatrix n r))
  have henergyMeas : Measurable (fun v : Fin r → ℝ ↦ ∑ i, (v i) ^ 2) := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).pow_const 2
  rw [uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel_apply]
  rw [show {v : Fin r → ℝ | ∑ i, (v i) ^ 2 ≤ threshold} =
      (fun v ↦ ∑ i, (v i) ^ 2) ⁻¹' Set.Iic threshold by rfl]
  rw [map_measureReal_apply hvectorMeas (measurableSet_Iic.preimage henergyMeas)]
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
    {z | ∑ i, (uniformFixedBlockHiddenCoordinateChordVector n r x y
      (u, initializationHiddenWeightMatrix n r z) i) ^ 2 ≤ threshold} ≤ _
  rw [show {z | ∑ i, (uniformFixedBlockHiddenCoordinateChordVector n r x y
      (u, initializationHiddenWeightMatrix n r z) i) ^ 2 ≤ threshold} =
      {z | ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 ≤ threshold} by
        ext z
        simp only [Set.mem_ofPred_eq]
        rw [show ∑ i, (uniformFixedBlockHiddenCoordinateChordVector n r x y
            (u, initializationHiddenWeightMatrix n r z) i) ^ 2 =
            ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          unfold uniformFixedBlockHiddenCoordinateChordVector initializationHiddenWeightMatrix a
          apply Finset.sum_congr rfl
          intro j _
          ring]]
  simpa only [a] using
    initialization_hiddenWeight_rows_weighted_sq_measureReal_le_chernoff n r a threshold c hc

end

end MMNNTrain
