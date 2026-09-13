import MMNNTrain.ConditionalKernelTailIntegration
import MMNNTrain.InitializationOuterWeightRowParametricLinearTail

/-!
Transport a uniform pointwise tail bound for a measurable-coefficient
outer-weight-row conditional kernel to the unconditional initialization law.
This is an abstract one-row integration interface: no concrete hidden-field
cap, finite union, complex event, or adaptive-dynamics assertion is made.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A uniform pointwise tail cap for the measurable-coefficient outer-row
kernel yields the same unconditional tail cap for its literal initialized
row-linear functional. -/
theorem initialization_outerWeightRowParametricLinearFunctional_absTail_measure_le
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℝ)
    (ha : Measurable a) {ε : ℝ} {c : ℝ≥0∞}
    (hkernel : ∀ e,
      initializationOuterWeightRowParametricLinearConditionalKernel n r k a e
        {x | ε ≤ |x|} ≤ c) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      {z | ε ≤ |∑ i,
        a (outerWeightRowEnvironmentTuple n r k z) i * z (.outerWeight k i)|} ≤ c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let X := outerWeightRowEnvironmentTuple n r k
  let Y := fun z : InitializationCoordinate n r → ℝ =>
    outerWeightRowLinearFunctional r (a (X z))
      (initializationOuterWeightRowVector n r k z)
  let κ := initializationOuterWeightRowParametricLinearConditionalKernel n r k a
  letI : IsFiniteKernel κ := by
    dsimp [κ, initializationOuterWeightRowParametricLinearConditionalKernel]
    infer_instance
  have hX : Measurable X := by
    dsimp [X]
    unfold outerWeightRowEnvironmentTuple
    exact measurable_pi_lambda _
      (fun j => measurable_pi_apply (j : InitializationCoordinate n r))
  letI : IsProbabilityMeasure (μ.map X) :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      (initialization_outerWeightRowParametricLinearFunctional_hasCondDistrib n r k a ha)
  have hintegrated := HasCondDistrib.measure_inter_preimage_le_mul_of_forall
    hcond (A := Set.univ) (B := {x | ε ≤ |x|}) MeasurableSet.univ
    (measurableSet_le measurable_const continuous_abs.measurable) (by
      intro e
      simpa only [κ] using hkernel e)
  have hmeasure : μ {z | ε ≤ |Y z|} ≤ c := by
    calc
      μ {z | ε ≤ |Y z|} = μ {z | X z ∈ (Set.univ : Set _) ∧
          Y z ∈ {x | ε ≤ |x|}} := by
        congr with z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      _ ≤ c * μ.map X Set.univ := hintegrated
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := by simp
  simpa only [μ, Y, X, outerWeightRowLinearFunctional,
    initializationOuterWeightRowVector] using hmeasure

end

end MMNNTrain
