import MMNNTrain.ConditionalKernelTailIntegration
import MMNNTrain.InitializationComplexOuterWeightRowParametricLinearTail

/-!
Transport of a uniform complex parametric conditional-kernel tail cap to one
actual initialized outer-weight row.  The coefficient map remains abstract:
no hidden-field identification, uniform variance proxy, adaptive choice, or
outer-field assertion is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A uniform ENNReal norm-tail cap for a measurable-coefficient complex
outer-row kernel yields the same cap for the literal initialized complex row
functional. -/
theorem initialization_complexOuterWeightRowParametricLinearFunctional_norm_tail_measure_le
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℂ)
    (ha : Measurable a) {ε : ℝ} {c : ℝ≥0∞}
    (hkernel : ∀ e,
      initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k a e
        {x | ε ≤ ‖x‖} ≤ c) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r
        (a (outerWeightRowEnvironmentTuple n r k z))
        (initializationOuterWeightRowVector n r k z)‖} ≤ c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let X := outerWeightRowEnvironmentTuple n r k
  let Y := fun z : InitializationCoordinate n r → ℝ =>
    complexOuterWeightRowLinearFunctional r (a (X z))
      (initializationOuterWeightRowVector n r k z)
  let κ := initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k a
  letI : IsFiniteKernel κ := by
    dsimp [κ, initializationComplexOuterWeightRowParametricLinearConditionalKernel]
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
      (initialization_complexOuterWeightRowParametricLinearFunctional_hasCondDistrib
        n r k a ha)
  have hintegrated := HasCondDistrib.measure_inter_preimage_le_mul_of_forall
    hcond (A := Set.univ) (B := {x | ε ≤ ‖x‖}) MeasurableSet.univ
    (measurableSet_le measurable_const continuous_norm.measurable) (by
      intro e
      simpa only [κ] using hkernel e)
  have hmeasure : μ {z | ε ≤ ‖Y z‖} ≤ c := by
    calc
      μ {z | ε ≤ ‖Y z‖} = μ {z | X z ∈ (Set.univ : Set _) ∧
          Y z ∈ {x | ε ≤ ‖x‖}} := by
        congr with z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      _ ≤ c * μ.map X Set.univ := hintegrated
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := by simp
  simpa only [μ, Y, X, complexOuterWeightRowLinearFunctional,
    initializationOuterWeightRowVector] using hmeasure

end

end MMNNTrain
