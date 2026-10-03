import MMNNTrain.Model.MathematicalAdapters.ConditionalPhaseProduct
import MMNNTrain.Initialization.Reference.InitializationCoordinateExclusion
import MMNNTrain.Model.Initialization.InitializationMarginals

/-!
Exact non-adaptive averaging of one initialized outer-bias coordinate.

The two offsets may be arbitrary measurable functions of every *other*
initialization coordinate.  Thus this is the precise finite-product form of
the population phase calculation.  It has no statement about a quantity which
also depends on the selected phase through an adaptive trajectory.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- Averaging a single outer-bias coordinate against offsets determined by
all remaining initialization coordinates gives the exact cosine correlation.
This is a non-adaptive finite-product identity. -/
theorem initialization_outerBias_conditional_sin_correlation
    {n r : ℕ} (k : Fin n)
    (a b : ((Finset.univ.erase (.outerBias k : InitializationCoordinate n r)) → ℝ) → ℝ)
    (ha : Measurable a) (hb : Measurable b) :
    (∫ z, Real.sin (a (initializationOtherCoordinateTuple (.outerBias k) z) +
        z (.outerBias k)) *
      Real.sin (b (initializationOtherCoordinateTuple (.outerBias k) z) +
        z (.outerBias k))
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))) =
      ∫ z, Real.cos (a (initializationOtherCoordinateTuple (.outerBias k) z) -
        b (initializationOtherCoordinateTuple (.outerBias k) z)) / 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let i : InitializationCoordinate n r := .outerBias k
  let other : (InitializationCoordinate n r → ℝ) →
      (Finset.univ.erase i) → ℝ := initializationOtherCoordinateTuple i
  let phase : (InitializationCoordinate n r → ℝ) → ℝ := Function.eval i
  let F : ((Finset.univ.erase i) → ℝ) × ℝ → ℝ := fun u =>
    Real.sin (a u.1 + u.2) * Real.sin (b u.1 + u.2)
  have hother : Measurable other := by
    dsimp [other, initializationOtherCoordinateTuple]
    apply measurable_pi_lambda
    intro j
    change Measurable (Function.eval (j : InitializationCoordinate n r))
    exact measurable_pi_apply _
  have hphase : Measurable phase := by
    dsimp [phase]
    exact measurable_pi_apply _
  have hF : Measurable F := by
    dsimp [F]
    fun_prop
  have hindep : IndepFun other phase μ := by
    dsimp [other, phase, μ, i]
    exact (initialization_coordinate_indepFun_otherCoordinateTuple
      (.outerBias k)).symm
  have hmap : Measure.map (fun z => (other z, phase z)) μ =
      (Measure.map other μ).prod fullPeriodUniformMeasure := by
    calc
      Measure.map (fun z => (other z, phase z)) μ =
          (Measure.map other μ).prod (Measure.map phase μ) :=
        hindep.map_prod_eq_prod_map_map hother.aemeasurable hphase.aemeasurable
      _ = (Measure.map other μ).prod fullPeriodUniformMeasure := by
        congr 1
        exact initialization_outerBias_map_eq n r k
  calc
    (∫ z, Real.sin (a (initializationOtherCoordinateTuple (.outerBias k) z) +
        z (.outerBias k)) *
      Real.sin (b (initializationOtherCoordinateTuple (.outerBias k) z) +
        z (.outerBias k)) ∂μ) =
        ∫ u, F u ∂Measure.map (fun z => (other z, phase z)) μ := by
      rw [integral_map (hother.prodMk hphase).aemeasurable hF.aestronglyMeasurable]
    _ = ∫ u, F u ∂(Measure.map other μ).prod fullPeriodUniformMeasure := by
      rw [hmap]
    _ = ∫ u, Real.cos (a u - b u) / 2 ∂Measure.map other μ := by
      exact integral_sin_add_mul_sin_add_prod_fullPeriodUniformMeasure
        (Measure.map other μ) a b ha hb
    _ = ∫ z, Real.cos (a (initializationOtherCoordinateTuple (.outerBias k) z) -
        b (initializationOtherCoordinateTuple (.outerBias k) z)) / 2 ∂μ := by
      have hG : AEStronglyMeasurable (fun u => Real.cos (a u - b u) / 2)
          (Measure.map other μ) :=
        ((ha.sub hb).cos.div_const 2).aestronglyMeasurable
      rw [integral_map hother.aemeasurable hG]

end

end MMNNTrain
