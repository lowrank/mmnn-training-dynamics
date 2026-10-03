import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenWeightRowsQuadraticLaplace
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordMatrixConditionalLaw

/-!
The exact fixed-block conditional quadratic profile of the initialized hidden
chord vector.  This is pointwise in the fixed block and contains no lower
chord, shell, averaged, empirical, or adaptive-dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- At a fixed uniform block, the hidden-chord conditional kernel is the
pushforward of the unchanged full hidden-weight matrix law. -/
theorem uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel_apply
    (n r : ℕ) (x y : ℝ) (u : UniformFixedBlock n) :
    uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => uniformFixedBlockHiddenCoordinateChordVector n r x y
          (u, initializationHiddenWeightMatrix n r z)) := by
  unfold uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel
  rw [Kernel.map_apply _
    (measurable_uniformFixedBlockHiddenCoordinateChordVector n r x y),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun w : Fin r → Fin n → ℝ => (u, w)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_uniformFixedBlockHiddenCoordinateChordVector n r x y
  have hmatrix : Measurable (initializationHiddenWeightMatrix n r) :=
    measurable_initializationHiddenWeightMatrix n r
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) hmatrix]
  rfl

/-- The exact quadratic Laplace profile of the conditional initialized
hidden-coordinate chord vector at a fixed uniform block. -/
theorem uniformFixedBlockHiddenCoordinateChordVector_conditional_quadraticProfile
    (n r : ℕ) (x y c : ℝ) (hc : 0 ≤ c) (u : UniformFixedBlock n) :
    ∫ v, Real.exp (-(c * ∑ i, (v i) ^ 2 / 2))
      ∂(uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u) =
      ∏ _ : Fin r, (Real.sqrt (1 + c *
        (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (Real.sin (u.1 j * x + u.2.1 j) -
            Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
  have hvectorMeas : Measurable (fun z : InitializationCoordinate n r → ℝ =>
      uniformFixedBlockHiddenCoordinateChordVector n r x y
        (u, initializationHiddenWeightMatrix n r z)) :=
    (measurable_uniformFixedBlockHiddenCoordinateChordVector n r x y).comp
      (measurable_const.prodMk (measurable_initializationHiddenWeightMatrix n r))
  have hintegrandMeas : Measurable (fun v : Fin r → ℝ =>
      Real.exp (-(c * ∑ i, (v i) ^ 2 / 2))) := by
    fun_prop
  rw [uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel_apply]
  rw [integral_map hvectorMeas.aemeasurable hintegrandMeas.aestronglyMeasurable]
  let a : Fin n → ℝ := fun j =>
    Real.sin (u.1 j * x + u.2.1 j) - Real.sin (u.1 j * y + u.2.1 j)
  have hvector (z : InitializationCoordinate n r → ℝ) :
      uniformFixedBlockHiddenCoordinateChordVector n r x y
        (u, initializationHiddenWeightMatrix n r z) =
        fun i => ∑ j, a j * z (.hiddenWeight i j) := by
    funext i
    unfold uniformFixedBlockHiddenCoordinateChordVector initializationHiddenWeightMatrix a
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      Real.exp (-(c * ∑ i,
        (uniformFixedBlockHiddenCoordinateChordVector n r x y
          (u, initializationHiddenWeightMatrix n r z) i) ^ 2 / 2))) =
      (fun z => Real.exp (-(c * ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2))) by
        funext z
        rw [hvector z]]
  simpa only [a] using
    initialization_hiddenWeight_rows_weighted_integral_exp_neg_mul_sq_sum_div_two n r a c hc

end

end MMNNTrain
