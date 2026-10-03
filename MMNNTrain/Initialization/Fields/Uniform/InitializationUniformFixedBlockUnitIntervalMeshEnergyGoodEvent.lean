import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockUnitIntervalMeshEnergyTail
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
The actual high-probability good event for the concrete real source mesh.

The unit-frequency support is almost sure, while the finite mesh/energy event
has the displayed explicit failure budget.  Their intersection is kept as one
event for downstream analytic uses.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The finite failure ledger for the concrete equal-spaced real source mesh. -/
def initializationUnitIntervalMeshEnergyFailureBudget
    (n r N : ℕ) (orders : Finset ℕ) (nodeBound energyBound : ℝ) : ENNReal :=
  ((N + 1 : ℕ) : ENNReal) * (r : ENNReal) *
      (∑ m : {m // m ∈ orders}, ENNReal.ofReal
        (2 * Real.exp (-nodeBound ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) +
    ENNReal.ofReal
      (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2)))

/-- The actual mesh-energy bad event is bounded by its named finite failure
ledger. -/
theorem initialization_unitIntervalMesh_energyMeshBadEvent_measure_le_failureBudget
    (n r N : ℕ) (orders : Finset ℕ) (hN : 0 < N)
    (horders : ∀ m ∈ orders, 0 < m) (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceGridEnergyMeshBadEvent
        n r (unitIntervalMesh N) orders nodeBound energyBound) ≤
      initializationUnitIntervalMeshEnergyFailureBudget
        n r N orders nodeBound energyBound := by
  exact initialization_unitIntervalMesh_energyMeshBadEvent_measure_le
    n r N orders hN horders hn hnodeBound henergyBound

/-- Unit-frequency support together with avoidance of the concrete source
mesh/energy failure event. -/
def initializationUnitIntervalMeshEnergyGoodEvent
    (n r N : ℕ) (orders : Finset ℕ) (nodeBound energyBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | initializationUniformFixedBlock n r z ∈
      uniformFixedBlockInnerFrequencyUnitEvent n} ∩
    (initializationSourceGridEnergyMeshBadEvent
      n r (unitIntervalMesh N) orders nodeBound energyBound)ᶜ

/-- The concrete real mesh-energy good event has probability at least one
minus its explicit finite ledger. -/
theorem initialization_unitIntervalMesh_energyMeshGoodEvent_measureReal_lower
    (n r N : ℕ) (orders : Finset ℕ) (hN : 0 < N)
    (horders : ∀ m ∈ orders, 0 < m) (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    1 - (initializationUnitIntervalMeshEnergyFailureBudget
      n r N orders nodeBound energyBound).toReal ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationUnitIntervalMeshEnergyGoodEvent
          n r N orders nodeBound energyBound) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let bad : Set (InitializationCoordinate n r → ℝ) :=
    initializationSourceGridEnergyMeshBadEvent
      n r (unitIntervalMesh N) orders nodeBound energyBound
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  have htail : μ bad ≤
      initializationUnitIntervalMeshEnergyFailureBudget
        n r N orders nodeBound energyBound := by
    dsimp only [μ, bad]
    exact initialization_unitIntervalMesh_energyMeshBadEvent_measure_le_failureBudget
      n r N orders hN horders hn hnodeBound henergyBound
  have hbudget_ne_top : initializationUnitIntervalMeshEnergyFailureBudget
      n r N orders nodeBound energyBound ≠ ∞ := by
    unfold initializationUnitIntervalMeshEnergyFailureBudget
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.mul_ne_top
      · apply ENNReal.mul_ne_top
        · exact ENNReal.coe_ne_top
        · exact ENNReal.coe_ne_top
      · apply ENNReal.sum_ne_top.mpr
        intro m _
        exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have htailReal : μ.real bad ≤
      (initializationUnitIntervalMeshEnergyFailureBudget
        n r N orders nodeBound energyBound).toReal := by
    rw [Measure.real]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hbudget_ne_top).mpr htail
  have hbase : 1 -
      (initializationUnitIntervalMeshEnergyFailureBudget
        n r N orders nodeBound energyBound).toReal ≤ μ.real (univ ∩ badᶜ) :=
    measureReal_inter_compl_lower_of_measure_le μ univ bad (by simp) htailReal
  have hsupport : ∀ᵐ z ∂μ,
      z ∈ {z | initializationUniformFixedBlock n r z ∈
        uniformFixedBlockInnerFrequencyUnitEvent n} := by
    change ∀ᵐ z ∂μ,
      initializationUniformFixedBlock n r z ∈ uniformFixedBlockInnerFrequencyUnitEvent n
    simpa only [μ] using
      ae_mem_initializationUniformFixedBlockInnerFrequencyUnitEvent n r
  have hsupport_eq :
      μ ({z | initializationUniformFixedBlock n r z ∈
        uniformFixedBlockInnerFrequencyUnitEvent n} ∩ badᶜ) = μ badᶜ :=
    Measure.measure_inter_eq_of_ae hsupport
  change 1 -
      (initializationUnitIntervalMeshEnergyFailureBudget
        n r N orders nodeBound energyBound).toReal ≤
      μ.real ({z | initializationUniformFixedBlock n r z ∈
        uniformFixedBlockInnerFrequencyUnitEvent n} ∩ badᶜ)
  calc
    1 - (initializationUnitIntervalMeshEnergyFailureBudget
        n r N orders nodeBound energyBound).toReal ≤ μ.real (univ ∩ badᶜ) := hbase
    _ = μ.real badᶜ := by simp
    _ = μ.real ({z | initializationUniformFixedBlock n r z ∈
        uniformFixedBlockInnerFrequencyUnitEvent n} ∩ badᶜ) := by
      simpa only [Measure.real] using congrArg ENNReal.toReal hsupport_eq.symm

/-- Every sample in the concrete good event obeys the uniform selected-order
real hidden derivative bound supplied by the mesh interpolation theorem. -/
theorem initializationUnitIntervalMeshEnergyGoodEvent_derivative_bound
    {n r : ℕ} (N : ℕ) (orders : Finset ℕ)
    (m : ℕ) (nodeBound : ℝ) {τ : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (hm : m ∈ orders)
    (hz : z ∈ initializationUnitIntervalMeshEnergyGoodEvent
      n r N orders nodeBound τ)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) x| ≤
      nodeBound + (√τ * √((n : ℝ) * 4 ^ (m + 1))) * (1 / N) := by
  exact abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_actual_unitIntervalMesh_energy
    N orders m nodeBound hN hm hz.2 hz.1 i hx

end

end MMNNTrain
