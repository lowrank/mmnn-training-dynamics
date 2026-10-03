import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorConditionalTail

/-!
The explicit conditional kernel for one positive-order hidden Taylor row is
the pushforward of the unchanged Gaussian row law.  This file turns that
identity into its fixed-block, finite-order tail inequality only.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The conditional law kernel of one row-linear hidden Taylor coefficient
over the uniform fixed block. -/
def uniformFixedBlockHiddenTaylorConditionalKernel (n r : ℕ) (i : Fin r) (m : ℕ) :
    Kernel (UniformFixedBlock n) ℝ :=
  ((Kernel.id ×ₖ Kernel.const (UniformFixedBlock n)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationHiddenWeightRowVector n r i))).map
    (fun ur : UniformFixedBlock n × (Fin n → ℝ) =>
      uniformFixedBlockHiddenTaylorLinearFunctional n r ur.1 ur.2 m))

/-- Evaluating the displayed kernel at a fixed block leaves only the
unconditional hidden-row law to be pushed forward. -/
theorem uniformFixedBlockHiddenTaylorConditionalKernel_apply
    (n r : ℕ) (i : Fin r) (m : ℕ) (u : UniformFixedBlock n) :
    uniformFixedBlockHiddenTaylorConditionalKernel n r i m u =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => uniformFixedBlockHiddenTaylorLinearFunctional n r u
          (initializationHiddenWeightRowVector n r i z) m) := by
  unfold uniformFixedBlockHiddenTaylorConditionalKernel
  rw [Kernel.map_apply _
    (measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r m),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun a : Fin n → ℝ => (u, a)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r m
  have hrow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ fun j => measurable_pi_apply _
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) hrow]
  rfl

/-- The row-linear hidden Taylor functional has the displayed conditional
kernel over the randomized uniform fixed block. -/
theorem initialization_uniformFixedBlockHiddenTaylorLinearFunctional_hasCondDistrib_kernel
    (n r : ℕ) (i : Fin r) (m : ℕ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        uniformFixedBlockHiddenTaylorLinearFunctional n r
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) m)
      (initializationUniformFixedBlock n r)
      (uniformFixedBlockHiddenTaylorConditionalKernel n r i m)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  simpa [uniformFixedBlockHiddenTaylorConditionalKernel] using
    (initialization_uniformFixedBlockHiddenTaylorLinearFunctional_hasCondDistrib n r i m)

/-- At a fixed value of the uniformly initialized block, the explicit
conditional kernel obeys the finite two-sided Gaussian tail of that hidden
Taylor row. -/
theorem uniformFixedBlockHiddenTaylorConditionalKernel_absTail_measure_le
    (n r : ℕ) (i : Fin r) (m : ℕ) (u : UniformFixedBlock n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformFixedBlockHiddenTaylorConditionalKernel n r i m u).real
      {x | ε ≤ |x|} ≤
      2 * Real.exp (-ε ^ 2 / (2 *
        (sourceRescaledHiddenTaylorVarianceProxy
          (fixedParametersOfUniformFixedBlock (r := r) u) m : ℝ))) := by
  rw [uniformFixedBlockHiddenTaylorConditionalKernel_apply]
  rw [map_measureReal_apply]
  · have htail := initialization_hiddenWeight_row_weighted_absTail_measure_le
      n r i
      (sourceRescaledInnerTaylorLinearCoefficient
        (fixedParametersOfUniformFixedBlock (r := r) u) m) hε
    rw [show (fun z : InitializationCoordinate n r → ℝ =>
        uniformFixedBlockHiddenTaylorLinearFunctional n r u
          (initializationHiddenWeightRowVector n r i z) m) ⁻¹'
        {x | ε ≤ |x|} =
        {z | ε ≤ |∑ j,
          sourceRescaledInnerTaylorLinearCoefficient
            (fixedParametersOfUniformFixedBlock (r := r) u) m j *
            z (.hiddenWeight i j)|} by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      unfold uniformFixedBlockHiddenTaylorLinearFunctional
        initializationHiddenWeightRowVector
      have hsum :
          (∑ j, z (.hiddenWeight i j) *
            sourceRescaledInnerTaylorLinearCoefficient
              (fixedParametersOfUniformFixedBlock (r := r) u) m j) =
            ∑ j, sourceRescaledInnerTaylorLinearCoefficient
              (fixedParametersOfUniformFixedBlock (r := r) u) m j *
              z (.hiddenWeight i j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsum]
      ]
    exact htail
  · exact
      (measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r m).comp
        (measurable_const.prodMk
          (measurable_pi_lambda _ fun j => measurable_pi_apply _))
  · exact measurableSet_le measurable_const continuous_abs.measurable

end

end MMNNTrain
