import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowConditionalLaw
import MMNNTrain.Initialization.ProbabilityBounds.InitializationLinearTails

/-!
Conditional Gaussian tails for deterministic linear functionals of one
initialized outer-weight row.  The coefficient vector is explicitly fixed;
no hidden-field or nonlinear outer-composition assertion is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- A deterministic linear functional of an outer-weight row. -/
def outerWeightRowLinearFunctional (r : ℕ) (a : Fin r → ℝ) (row : Fin r → ℝ) : ℝ :=
  ∑ i, a i * row i

/-- The deterministic row-linear functional is measurable. -/
theorem measurable_outerWeightRowLinearFunctional (r : ℕ) (a : Fin r → ℝ) :
    Measurable (outerWeightRowLinearFunctional r a) := by
  unfold outerWeightRowLinearFunctional
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul (measurable_pi_apply i)

/-- The explicit conditional kernel of a deterministic linear functional of
one outer-weight row, conditioned on all coordinates outside that row. -/
def initializationOuterWeightRowLinearConditionalKernel (n r : ℕ) (k : Fin n)
    (a : Fin r → ℝ) :
    Kernel ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) ℝ :=
  (Kernel.const _
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterWeightRowVector n r k))).map
    (outerWeightRowLinearFunctional r a)

/-- The row-linear functional has the displayed conditional Gaussian kernel. -/
theorem initialization_outerWeightRowLinearFunctional_hasCondDistrib
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        outerWeightRowLinearFunctional r a
          (initializationOuterWeightRowVector n r k z))
      (outerWeightRowEnvironmentTuple n r k)
      (initializationOuterWeightRowLinearConditionalKernel n r k a)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  change HasCondDistrib
    (outerWeightRowLinearFunctional r a ∘ initializationOuterWeightRowVector n r k)
    (outerWeightRowEnvironmentTuple n r k)
    ((Kernel.const _
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterWeightRowVector n r k))).map
      (outerWeightRowLinearFunctional r a))
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
  exact (initialization_outerWeightRowVector_hasCondDistrib n r k).comp_left
    (measurable_outerWeightRowLinearFunctional r a)

/-- At each environment point, the conditional kernel is the pushforward of
the unchanged Gaussian row law. -/
theorem initializationOuterWeightRowLinearConditionalKernel_apply
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterWeightRowLinearConditionalKernel n r k a e =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => ∑ i, a i * z (.outerWeight k i)) := by
  unfold initializationOuterWeightRowLinearConditionalKernel
  rw [Kernel.map_apply _ (measurable_outerWeightRowLinearFunctional r a),
    Kernel.const_apply]
  have hrow : Measurable (initializationOuterWeightRowVector n r k) := by
    unfold initializationOuterWeightRowVector
    exact measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [Measure.map_map (measurable_outerWeightRowLinearFunctional r a) hrow]
  rfl

/-- The two-sided finite Gaussian tail for a deterministic linear functional
of one initialized outer-weight row. -/
theorem initialization_outerWeight_row_weighted_absTail_measure_le
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |∑ i, a i * z (.outerWeight k i)|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (outerWeightLinearVarianceProxy r a : ℝ))) := by
  have hPos :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ ∑ i, a i * z (.outerWeight k i)} ≤
        Real.exp (-ε ^ 2 /
          (2 * (outerWeightLinearVarianceProxy r a : ℝ))) :=
    initialization_outerWeight_row_weighted_measure_ge_le n r k a hε
  have hNeg :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ -(∑ i, a i * z (.outerWeight k i))} ≤
        Real.exp (-ε ^ 2 /
          (2 * (outerWeightLinearVarianceProxy r a : ℝ))) := by
    simpa only [Pi.neg_apply] using
      (initialization_outerWeight_row_weighted_hasSubgaussianMGF n r k a).neg.measure_ge_le hε
  have hset :
      {z : InitializationCoordinate n r → ℝ | ε ≤ |∑ i, a i * z (.outerWeight k i)|} =
        {z | ε ≤ ∑ i, a i * z (.outerWeight k i)} ∪
          {z | ε ≤ -(∑ i, a i * z (.outerWeight k i))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε ≤ ∑ i, a i * z (.outerWeight k i)} ∪
          {z | ε ≤ -(∑ i, a i * z (.outerWeight k i))}) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ ∑ i, a i * z (.outerWeight k i)} +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ -(∑ i, a i * z (.outerWeight k i))} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 /
          (2 * (outerWeightLinearVarianceProxy r a : ℝ))) +
        Real.exp (-ε ^ 2 /
          (2 * (outerWeightLinearVarianceProxy r a : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 /
          (2 * (outerWeightLinearVarianceProxy r a : ℝ))) := by ring

/-- The same exact Gaussian tail holds pointwise for the conditional row
kernel, uniformly in the complementary environment. -/
theorem initializationOuterWeightRowLinearConditionalKernel_absTail_measure_le
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationOuterWeightRowLinearConditionalKernel n r k a e).real
      {x | ε ≤ |x|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (outerWeightLinearVarianceProxy r a : ℝ))) := by
  rw [initializationOuterWeightRowLinearConditionalKernel_apply]
  rw [map_measureReal_apply]
  · rw [show (fun z : InitializationCoordinate n r → ℝ =>
        ∑ i, a i * z (.outerWeight k i)) ⁻¹' {x | ε ≤ |x|} =
        {z | ε ≤ |∑ i, a i * z (.outerWeight k i)|} by
      ext z
      rfl]
    exact initialization_outerWeight_row_weighted_absTail_measure_le n r k a hε
  · apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul (measurable_pi_apply _)
  · exact measurableSet_le measurable_const continuous_abs.measurable

end

end MMNNTrain
