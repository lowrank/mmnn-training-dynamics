import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeEnergyMeshTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorUnconditionalTail
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
The actual complex disk-lattice high-probability event.

It combines the almost-sure unit-frequency support with the complement of the
literal complex lattice/row-energy failure event.  Consequently it controls
only the centred complex hidden coordinate on the specified disk; it says
nothing about hidden biases, full network coordinates, or later dynamics.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The exact finite tail ledger for the selected complex disk lattice and
all hidden-weight rows. -/
def initializationComplexDiskLatticeEnergyFailureBudget
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound : ℝ) : ENNReal :=
  (∑ _ξ ∈ complexDiskLatticeMesh R N, ∑ _i : Fin r,
    ENNReal.ofReal
      (4 * Real.exp (-(nodeBound / 2) ^ 2 /
        (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))))) +
    ENNReal.ofReal
      (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2)))

/-- Unit-frequency support together with avoidance of the actual complex
disk-lattice/row-energy failure event. -/
def initializationComplexDiskLatticeEnergyGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | initializationUniformFixedBlock n r z ∈
      uniformFixedBlockInnerFrequencyUnitEvent n} ∩
    (initializationComplexDiskLatticeEnergyMeshBadEvent
      n r R N nodeBound energyBound)ᶜ

/-- The literal complex lattice/energy failure event is bounded by its named
finite ledger. -/
theorem initialization_complexDiskLattice_energyMeshBadEvent_measure_le_failureBudget
    (n r : ℕ) (R : ℝ) (N : ℕ) (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationComplexDiskLatticeEnergyMeshBadEvent
        n r R N nodeBound energyBound) ≤
      initializationComplexDiskLatticeEnergyFailureBudget
        n r R N nodeBound energyBound := by
  exact initialization_complexDiskLatticeEnergyMeshBadEvent_measure_le
    n r R N hn hnodeBound henergyBound

/-- The complex disk-lattice good event has probability at least one minus
its exact finite failure ledger. -/
theorem initialization_complexDiskLattice_energyMeshGoodEvent_measureReal_lower
    (n r : ℕ) (R : ℝ) (N : ℕ) (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeEnergyGoodEvent
          n r R N nodeBound energyBound) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let bad : Set (InitializationCoordinate n r → ℝ) :=
    initializationComplexDiskLatticeEnergyMeshBadEvent
      n r R N nodeBound energyBound
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  have htail : μ bad ≤
      initializationComplexDiskLatticeEnergyFailureBudget
        n r R N nodeBound energyBound := by
    dsimp only [μ, bad]
    exact initialization_complexDiskLattice_energyMeshBadEvent_measure_le_failureBudget
      n r R N hn hnodeBound henergyBound
  have hbudget_ne_top : initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound ≠ ∞ := by
    unfold initializationComplexDiskLatticeEnergyFailureBudget
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.sum_ne_top.mpr
      intro ξ _
      apply ENNReal.sum_ne_top.mpr
      intro i _
      exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have htailReal : μ.real bad ≤
      (initializationComplexDiskLatticeEnergyFailureBudget
        n r R N nodeBound energyBound).toReal := by
    rw [Measure.real]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hbudget_ne_top).mpr htail
  have hbase : 1 -
      (initializationComplexDiskLatticeEnergyFailureBudget
        n r R N nodeBound energyBound).toReal ≤ μ.real (univ ∩ badᶜ) :=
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
      (initializationComplexDiskLatticeEnergyFailureBudget
        n r R N nodeBound energyBound).toReal ≤
      μ.real ({z | initializationUniformFixedBlock n r z ∈
        uniformFixedBlockInnerFrequencyUnitEvent n} ∩ badᶜ)
  calc
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
        n r R N nodeBound energyBound).toReal ≤ μ.real (univ ∩ badᶜ) := hbase
    _ = μ.real badᶜ := by simp
    _ = μ.real ({z | initializationUniformFixedBlock n r z ∈
        uniformFixedBlockInnerFrequencyUnitEvent n} ∩ badᶜ) := by
      simpa only [Measure.real] using congrArg ENNReal.toReal hsupport_eq.symm

/-- On the complex disk-lattice good event, the centered complex hidden
coordinate has the explicit uniform disk envelope. -/
theorem initializationComplexDiskLatticeEnergyGoodEvent_centeredComplexHiddenCoordinate_bound
    {n r : ℕ} (R nodeBound energyBound : ℝ) (N : ℕ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeEnergyGoodEvent
      n r R N nodeBound energyBound)
    (i : Fin r) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ z‖ ≤
      nodeBound +
        (√energyBound * √(n : ℝ) * Real.exp R) * (2 * R / N) := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    change ∀ j, |z (.innerFrequency j)| ≤ 1
    have hfixed := hz.1
    change ∀ j, |z (.innerFrequency j)| ≤ 1 at hfixed
    exact hfixed
  simpa using
    norm_initializationCenteredComplexHiddenCoordinate_le_of_actual_complexDiskLattice_energy_mesh
      R 1 nodeBound N hz.2 hR hN (by norm_num) hfrequency i hζ

end

end MMNNTrain
