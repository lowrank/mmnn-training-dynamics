import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeMesh
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenFiniteSiteEnergyMeshTail

/-!
The complex finite-site/row-energy ledger specialized to the explicit disk
lattice.  The node sum is deliberately retained in its literal finite form;
the lattice cardinality theorem can later compress it when a numerical failure
budget is chosen.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The complex disk-lattice bad event: a selected lattice node exceeds its
centred hidden-coordinate bound, or one hidden-weight row exceeds its energy
cap. -/
def initializationComplexDiskLatticeEnergyMeshBadEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationComplexHiddenFiniteSiteEnergyMeshBadEvent
    n r (complexDiskLatticeMesh R N) nodeBound energyBound

/-- The explicit complex disk lattice has the literal node-row Gaussian tail
sum plus the all-hidden-row energy tail. -/
theorem initialization_complexDiskLatticeEnergyMeshBadEvent_measure_le
    (n r : ℕ) (R : ℝ) (N : ℕ)
    (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationComplexDiskLatticeEnergyMeshBadEvent
        n r R N nodeBound energyBound) ≤
      (∑ _ξ ∈ complexDiskLatticeMesh R N, ∑ _i : Fin r,
        ENNReal.ofReal
          (4 * Real.exp (-(nodeBound / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))))) +
        ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
  exact initialization_complexHiddenFiniteSiteEnergyMeshBadEvent_measure_le
    n r R (complexDiskLatticeMesh R N)
    (fun ξ hξ => norm_le_of_mem_complexDiskLatticeMesh hξ)
    hn hnodeBound henergyBound

/-- Outside the complex disk-lattice bad event, the explicit `2 R / N` cover
turns the lattice-node and row-energy controls into a uniform centred complex
hidden-coordinate envelope on the radius-`R` disk. -/
theorem norm_initializationCenteredComplexHiddenCoordinate_le_of_actual_complexDiskLattice_energy_mesh
    {n r : ℕ} (R Ω nodeBound : ℝ) (N : ℕ)
    {z : InitializationCoordinate n r → ℝ} {energyBound : ℝ}
    (hbad : z ∉ initializationComplexDiskLatticeEnergyMeshBadEvent
      n r R N nodeBound energyBound)
    (hR : 0 < R) (hN : 0 < N) (hΩ : 0 ≤ Ω)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ Ω)
    (i : Fin r) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ z‖ ≤
      nodeBound +
        (√energyBound * √(n : ℝ) * (Ω * Real.exp (Ω * R))) * (2 * R / N) := by
  have hδ : 0 ≤ 2 * R / (N : ℝ) := by positivity
  exact norm_initializationCenteredComplexHiddenCoordinate_le_of_actual_finiteSite_energy_mesh
    (complexDiskLatticeMesh R N) R Ω nodeBound (2 * R / N) hbad hΩ hδ hfrequency
    (fun ξ hξ => norm_le_of_mem_complexDiskLatticeMesh hξ)
    (complexDiskLatticeMesh_covers hR hN) i hζ

end

end MMNNTrain
