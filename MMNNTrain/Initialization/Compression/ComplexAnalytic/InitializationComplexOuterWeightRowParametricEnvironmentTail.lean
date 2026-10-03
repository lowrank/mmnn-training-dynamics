import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegration
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterWeightRowParametricVarianceEnvelopeTail

/-!
Integration of the zero-safe complex parametric outer-row variance envelope
over a measurable complementary-environment set.  Coefficients remain an
abstract measurable map; this is neither a hidden-field identification nor
an adaptive or unconditional tail statement.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- If a measurable complex outer-row coefficient map is uniformly bounded
on a measurable environment set, the simultaneous environment-and-norm-tail
event is bounded by the common zero-safe variance envelope times the exact
environment-set mass. -/
theorem initialization_complexOuterWeightRowParametricLinearFunctional_norm_tail_inter_environment_measure_le
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℂ)
    (ha : Measurable a) (A : Set
      ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
        Finset (InitializationCoordinate n r)) → ℝ))
    (hA : MeasurableSet A) (hr : r ≠ 0) {H : ℝ} (hH : 0 < H)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcoeff : ∀ e ∈ A, ∀ i, ‖a e i‖ ≤ H) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      {z | outerWeightRowEnvironmentTuple n r k z ∈ A ∧
        ε ≤ ‖complexOuterWeightRowLinearFunctional r
          (a (outerWeightRowEnvironmentTuple n r k z))
          (initializationOuterWeightRowVector n r k z)‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (H ^ 2 / 3)))) *
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (outerWeightRowEnvironmentTuple n r k) A := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let X := outerWeightRowEnvironmentTuple n r k
  let Y := fun z : InitializationCoordinate n r → ℝ =>
    complexOuterWeightRowLinearFunctional r (a (X z))
      (initializationOuterWeightRowVector n r k z)
  let κ := initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k a
  let c : ℝ := 4 * Real.exp (-(ε / 2) ^ 2 / (2 * (H ^ 2 / 3)))
  letI : IsFiniteKernel κ := by
    dsimp [κ, initializationComplexOuterWeightRowParametricLinearConditionalKernel]
    infer_instance
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      (initialization_complexOuterWeightRowParametricLinearFunctional_hasCondDistrib
        n r k a ha)
  have hB : MeasurableSet {x : ℂ | ε ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hintegrated := HasCondDistrib.measure_inter_preimage_le_mul hcond hA hB
    (c := ENNReal.ofReal c) (by
      intro e he
      have htailReal : (κ e).real {x : ℂ | ε ≤ ‖x‖} ≤ c := by
        simpa only [κ, c] using
          initializationComplexOuterWeightRowParametricLinearConditionalKernel_norm_tail_measure_le_of_norm_le
            n r k a ha e hr hH (hcoeff e he) hε
      have hkernel_ne_top : κ e {x : ℂ | ε ≤ ‖x‖} ≠ ∞ :=
        measure_ne_top _ _
      calc
        κ e {x : ℂ | ε ≤ ‖x‖} =
            ENNReal.ofReal ((κ e {x : ℂ | ε ≤ ‖x‖}).toReal) :=
          (ENNReal.ofReal_toReal hkernel_ne_top).symm
        _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal htailReal)
  simpa only [Set.mem_ofPred_eq, μ, X, Y, c] using hintegrated

end

end MMNNTrain
