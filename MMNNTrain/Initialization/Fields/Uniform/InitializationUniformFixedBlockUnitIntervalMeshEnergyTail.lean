import MMNNTrain.Initialization.SourceOutput.InitializationUnitIntervalMesh
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockSourceGridEnergyMeshCardinalityTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockSourceGridEnergyMeshEnvelope

/-!
The concrete equal-spaced source mesh inserted into the actual hidden-derivative
tail and interpolation interfaces.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The actual equal-spaced source mesh has its literal cardinality budget:
`N + 1` sites, `r` rows, and the selected derivative orders. -/
theorem initialization_unitIntervalMesh_energyMeshBadEvent_measure_le
    (n r N : ℕ) (orders : Finset ℕ) (hN : 0 < N)
    (horders : ∀ m ∈ orders, 0 < m) (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceGridEnergyMeshBadEvent
        n r (unitIntervalMesh N) orders nodeBound energyBound) ≤
      ((N + 1 : ℕ) : ENNReal) * (r : ENNReal) *
          (∑ m : {m // m ∈ orders}, ENNReal.ofReal
            (2 * Real.exp (-nodeBound ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) +
        ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
  have hsites : ∀ t ∈ unitIntervalMesh N, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    exact mem_Icc_of_mem_unitIntervalMesh hN ht
  simpa only [card_unitIntervalMesh hN] using
    initialization_sourceGridEnergyMeshBadEvent_measure_le_card
      n r (unitIntervalMesh N) orders hsites horders hn hnodeBound henergyBound

/-- Outside the one concrete equal-spaced source-grid/energy bad event, the
unit-frequency support gives the actual uniform hidden derivative envelope. -/
theorem abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_actual_unitIntervalMesh_energy
    {n r : ℕ} (N : ℕ) (orders : Finset ℕ)
    (m : ℕ) (nodeBound : ℝ) {τ : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (hm : m ∈ orders)
    (htail : z ∉ initializationSourceGridEnergyMeshBadEvent
      n r (unitIntervalMesh N) orders nodeBound τ)
    (hfrequency : initializationUniformFixedBlock n r z ∈
      uniformFixedBlockInnerFrequencyUnitEvent n)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) x| ≤
      nodeBound + (√τ * √((n : ℝ) * 4 ^ (m + 1))) * (1 / N) := by
  apply abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_actual_gridTail_energy
    (unitIntervalMesh N) orders m nodeBound hm
  · intro hgrid
    apply htail
    exact Or.inl hgrid
  · exact hfrequency
  · intro henergy
    apply htail
    exact Or.inr henergy
  · exact unitIntervalMesh_covers hN
  · exact hx

end

end MMNNTrain
