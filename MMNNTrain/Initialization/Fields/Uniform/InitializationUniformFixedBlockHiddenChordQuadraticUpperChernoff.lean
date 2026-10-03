import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenWeightRowsQuadraticUpperChernoff
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordQuadraticProfile

/-!
Fixed-block conditional upper Chernoff tails for initialized hidden-coordinate
chord energy.  This is the positive-Laplace counterpart of the existing lower
tail and remains pointwise in the uniformly initialized fixed block.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- At every fixed uniform block, initialized hidden-coordinate chord energy
has the exact positive-Chernoff upper tail below its one-row variance threshold. -/
theorem uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel_sq_measureReal_ge_chernoff
    (n r : ℕ) (x y threshold c : ℝ) (hc : 0 ≤ c) (u : UniformFixedBlock n)
    (hcv : c * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
      (Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ) < 1) :
    (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u).real
      {v | threshold ≤ ∑ i, (v i) ^ 2} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ _ : Fin r, (Real.sqrt (1 - c *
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
  rw [show {v : Fin r → ℝ | threshold ≤ ∑ i, (v i) ^ 2} =
      (fun v ↦ ∑ i, (v i) ^ 2) ⁻¹' Set.Ici threshold by rfl]
  rw [map_measureReal_apply hvectorMeas (measurableSet_Ici.preimage henergyMeas)]
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
    {z | threshold ≤ ∑ i, (uniformFixedBlockHiddenCoordinateChordVector n r x y
      (u, initializationHiddenWeightMatrix n r z) i) ^ 2} ≤ _
  rw [show {z | threshold ≤ ∑ i, (uniformFixedBlockHiddenCoordinateChordVector n r x y
      (u, initializationHiddenWeightMatrix n r z) i) ^ 2} =
      {z | threshold ≤ ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2} by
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
    initialization_hiddenWeight_rows_weighted_sq_measureReal_ge_chernoff n r a threshold c hc hcv

end

end MMNNTrain
