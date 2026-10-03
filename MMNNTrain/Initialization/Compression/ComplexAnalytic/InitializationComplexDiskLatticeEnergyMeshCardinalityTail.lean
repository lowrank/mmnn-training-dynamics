import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeEnergyMeshTail

/-!
The cardinality-compressed probability ledger for the explicit complex disk
lattice.  This file only simplifies the literal finite node sum; the tail and
the all-row energy term remain the exact ones proved upstream.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The complex disk-lattice bad event costs at most its explicit
`4 (N + 1)^2 r` common node tail, plus the unchanged all-hidden-row energy
tail. -/
theorem initialization_complexDiskLatticeEnergyMeshBadEvent_measure_le_card
    (n r : ℕ) (R : ℝ) (N : ℕ) (hN : 0 < N) (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationComplexDiskLatticeEnergyMeshBadEvent
        n r R N nodeBound energyBound) ≤
      ((4 * (N + 1) ^ 2 : ℕ) : ENNReal) * (r : ENNReal) *
          ENNReal.ofReal
            (4 * Real.exp (-(nodeBound / 2) ^ 2 /
              (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) +
        ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
  let q : ENNReal := ENNReal.ofReal
    (4 * Real.exp (-(nodeBound / 2) ^ 2 /
      (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))))
  let e : ENNReal := ENNReal.ofReal
    (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2)))
  have hcard : (complexDiskLatticeMesh R N).card ≤ 4 * (N + 1) ^ 2 :=
    card_complexDiskLatticeMesh_le hN
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeEnergyMeshBadEvent
          n r R N nodeBound energyBound) ≤
        (∑ _ξ ∈ complexDiskLatticeMesh R N, ∑ _i : Fin r, q) + e := by
      simpa only [q, e] using
        initialization_complexDiskLatticeEnergyMeshBadEvent_measure_le
          n r R N hn hnodeBound henergyBound
    _ = ((complexDiskLatticeMesh R N).card : ENNReal) * (r : ENNReal) * q + e := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ ((4 * (N + 1) ^ 2 : ℕ) : ENNReal) * (r : ENNReal) * q + e := by
      gcongr
    _ = ((4 * (N + 1) ^ 2 : ℕ) : ENNReal) * (r : ENNReal) *
          ENNReal.ofReal
            (4 * Real.exp (-(nodeBound / 2) ^ 2 /
              (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) +
        ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
      rfl

end

end MMNNTrain
