import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockSourceGridEnergyMeshTail

/-!
The cardinality form of the actual real source-grid/row-energy failure budget.

This removes only repeated constant finite sums.  A later concrete mesh can
therefore substitute its cardinality without reopening the probability proof.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The actual source-grid/energy bad event costs the product of the grid,
row, and selected-order cardinalities times its common node tail, plus the
all-row energy tail. -/
theorem initialization_sourceGridEnergyMeshBadEvent_measure_le_card
    (n r : ℕ) (sites : Finset ℝ) (orders : Finset ℕ)
    (hsites : ∀ t ∈ sites, t ∈ Icc (0 : ℝ) 1)
    (horders : ∀ m ∈ orders, 0 < m) (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceGridEnergyMeshBadEvent n r sites orders nodeBound energyBound) ≤
      (sites.card : ENNReal) * (r : ENNReal) *
          (∑ m : {m // m ∈ orders}, ENNReal.ofReal
            (2 * Real.exp (-nodeBound ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) +
        ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceGridEnergyMeshBadEvent n r sites orders nodeBound energyBound) ≤
        (∑ _t ∈ sites, ∑ _i : Fin r, ∑ m : {m // m ∈ orders},
          ENNReal.ofReal
            (2 * Real.exp (-nodeBound ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) +
          ENNReal.ofReal
            (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) :=
      initialization_sourceGridEnergyMeshBadEvent_measure_le
        n r sites orders hsites horders hn hnodeBound henergyBound
    _ = (sites.card : ENNReal) * (r : ENNReal) *
          (∑ m : {m // m ∈ orders}, ENNReal.ofReal
            (2 * Real.exp (-nodeBound ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) +
          ENNReal.ofReal
            (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end

end MMNNTrain
