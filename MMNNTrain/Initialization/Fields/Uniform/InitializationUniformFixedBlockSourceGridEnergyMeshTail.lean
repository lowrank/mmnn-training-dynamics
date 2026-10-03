import MMNNTrain.Initialization.EntryEvent.InitializationAllHiddenWeightRowEnergyTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockSourceGridHiddenTail

/-!
The literal probability ledger for the two finite bad events used by the
actual source-grid energy mesh envelope.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The finite bad event for the real source-mesh envelope: a selected
derivative node exceeds its bound, or one hidden row exceeds its energy cap. -/
def initializationSourceGridEnergyMeshBadEvent
    (n r : ℕ) (sites : Finset ℝ) (orders : Finset ℕ)
    (nodeBound energyBound : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  initializationSourceGridHiddenTaylorDerivativeAbsTailEvent n r sites orders nodeBound ∪
    allHiddenWeightRowEnergyTailEvent n r energyBound

/-- The actual source-grid/energy mesh bad event has exactly the sum of the
unconditional derivative-grid and all-row energy budgets. -/
theorem initialization_sourceGridEnergyMeshBadEvent_measure_le
    (n r : ℕ) (sites : Finset ℝ) (orders : Finset ℕ)
    (hsites : ∀ t ∈ sites, t ∈ Icc (0 : ℝ) 1)
    (horders : ∀ m ∈ orders, 0 < m) (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceGridEnergyMeshBadEvent n r sites orders nodeBound energyBound) ≤
      (∑ _t ∈ sites, ∑ _i : Fin r, ∑ m : {m // m ∈ orders},
        ENNReal.ofReal
          (2 * Real.exp (-nodeBound ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) +
        ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hgrid : μ (initializationSourceGridHiddenTaylorDerivativeAbsTailEvent
      n r sites orders nodeBound) ≤
      ∑ _t ∈ sites, ∑ _i : Fin r, ∑ m : {m // m ∈ orders},
        ENNReal.ofReal
          (2 * Real.exp (-nodeBound ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) :=
    initialization_sourceGridHiddenTaylorDerivative_absTail_measure_le_four_pow_div_three
      n r sites orders hsites horders hn hnodeBound
  have henergyReal : μ.real (allHiddenWeightRowEnergyTailEvent n r energyBound) ≤
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2)) :=
    initialization_allHiddenWeight_row_energy_tail_measureReal_le_two_mul_r_mul_n_mul_exp
      n r hn henergyBound
  have henergy : μ (allHiddenWeightRowEnergyTailEvent n r energyBound) ≤
      ENNReal.ofReal
        (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
    have hne : μ (allHiddenWeightRowEnergyTailEvent n r energyBound) ≠ ∞ :=
      measure_ne_top _ _
    calc
      μ (allHiddenWeightRowEnergyTailEvent n r energyBound) =
          ENNReal.ofReal (μ.real (allHiddenWeightRowEnergyTailEvent n r energyBound)) := by
        rw [Measure.real]
        exact (ENNReal.ofReal_toReal hne).symm
      _ ≤ ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) :=
        ENNReal.ofReal_le_ofReal henergyReal
  change μ
    (initializationSourceGridHiddenTaylorDerivativeAbsTailEvent n r sites orders nodeBound ∪
      allHiddenWeightRowEnergyTailEvent n r energyBound) ≤ _
  exact (measure_union_le _ _).trans (add_le_add hgrid henergy)

end

end MMNNTrain
