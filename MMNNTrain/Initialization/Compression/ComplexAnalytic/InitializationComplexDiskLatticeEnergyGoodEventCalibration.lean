import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeEnergyGoodEvent
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeEnergyMeshCalibration

/-!
Calibration transport for the actual complex disk-lattice good event.

This file converts only its named finite `ENNReal` failure ledger to the real
scalar ledger already calibrated upstream.  It does not add any hidden-bias,
outer-coordinate, or training-dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The named literal complex disk-lattice failure budget has the expected
real finite-sum form. -/
theorem initializationComplexDiskLatticeEnergyFailureBudget_toReal
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound : ℝ) :
    (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal =
      (complexDiskLatticeMesh R N).card * (r : ℝ) *
          (4 * Real.exp (-(nodeBound / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2)) := by
  have hnodeNonneg : 0 ≤ 4 * Real.exp (-(nodeBound / 2) ^ 2 /
      (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))) := by positivity
  have henergyNonneg : 0 ≤
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2)) := by
    positivity
  have hinner : ∀ ξ : ℂ,
      (∑ _i : Fin r, ENNReal.ofReal
        (4 * Real.exp (-(nodeBound / 2) ^ 2 /
          (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))))) ≠ ∞ := by
    intro ξ
    apply ENNReal.sum_ne_top.mpr
    intro i _
    exact ENNReal.ofReal_ne_top
  have hnodefinite :
      (∑ _ξ ∈ complexDiskLatticeMesh R N, ∑ _i : Fin r, ENNReal.ofReal
        (4 * Real.exp (-(nodeBound / 2) ^ 2 /
          (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))))) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro ξ _
    exact hinner ξ
  unfold initializationComplexDiskLatticeEnergyFailureBudget
  rw [ENNReal.toReal_add hnodefinite ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_sum (fun ξ _ => hinner ξ)]
  rw [ENNReal.toReal_ofReal henergyNonneg]
  apply congrArg (fun x : ℝ => x +
    2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2)))
  calc
    (∑ ξ ∈ complexDiskLatticeMesh R N,
        (∑ _i : Fin r, ENNReal.ofReal
          (4 * Real.exp (-(nodeBound / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))))).toReal) =
        ∑ _ξ ∈ complexDiskLatticeMesh R N, ∑ _i : Fin r,
          4 * Real.exp (-(nodeBound / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))) := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
      apply Finset.sum_congr rfl
      intro i hi
      exact ENNReal.toReal_ofReal hnodeNonneg
    _ = (complexDiskLatticeMesh R N).card * (r : ℝ) *
        (4 * Real.exp (-(nodeBound / 2) ^ 2 /
          (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-- The logarithmically calibrated complex disk-lattice good event has real
probability at least `1 - δ`.  Its sole content is the centred hidden
coordinate event already defined upstream. -/
theorem initializationComplexDiskLatticeEnergyGoodEvent_measureReal_lower_calibrated
    (n r : ℕ) (R : ℝ) (N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ ≤ 4 * (r : ℝ) * (n : ℝ)) :
    1 - δ ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeEnergyGoodEvent n r R N
          (complexDiskLatticeNodeThreshold r R N δ)
          (complexDiskLatticeEnergyThreshold n r δ)) := by
  have hnodeBound : 0 < complexDiskLatticeNodeThreshold r R N δ :=
    complexDiskLatticeNodeThreshold_pos r R N hr hδ hnodeBudget
  have henergyBound : 0 ≤ complexDiskLatticeEnergyThreshold n r δ :=
    complexDiskLatticeEnergyThreshold_nonneg n r hδ henergyBudget
  have hprob := initialization_complexDiskLattice_energyMeshGoodEvent_measureReal_lower
    n r R N hn hnodeBound henergyBound
  have hcardNat : (complexDiskLatticeMesh R N).card ≤ 4 * (N + 1) ^ 2 :=
    card_complexDiskLatticeMesh_le hN
  have hcard : ((complexDiskLatticeMesh R N).card : ℝ) ≤
      ((4 * (N + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hledger :
      (initializationComplexDiskLatticeEnergyFailureBudget n r R N
        (complexDiskLatticeNodeThreshold r R N δ)
        (complexDiskLatticeEnergyThreshold n r δ)).toReal ≤ δ := by
    rw [initializationComplexDiskLatticeEnergyFailureBudget_toReal]
    have hscalar := complexDiskLattice_cardinality_real_failure_le
      n r R N hn hr hδ hnodeBudget henergyBudget
    calc
      (complexDiskLatticeMesh R N).card * (r : ℝ) *
          (4 * Real.exp (-(complexDiskLatticeNodeThreshold r R N δ / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) +
        2 * (r : ℝ) * (n : ℝ) *
          Real.exp (-(3 * complexDiskLatticeEnergyThreshold n r δ / 2)) ≤
        ((4 * (N + 1) ^ 2 : ℕ) : ℝ) * (r : ℝ) *
          (4 * Real.exp (-(complexDiskLatticeNodeThreshold r R N δ / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) +
        2 * (r : ℝ) * (n : ℝ) *
          Real.exp (-(3 * complexDiskLatticeEnergyThreshold n r δ / 2)) := by
            gcongr
      _ = (complexDiskLatticeNodeTailCount r N : ℝ) *
          (4 * Real.exp (-(complexDiskLatticeNodeThreshold r R N δ / 2) ^ 2 /
            (2 * (Real.exp (2 * R) / 3)))) +
        2 * (r : ℝ) * (n : ℝ) *
          Real.exp (-(3 * complexDiskLatticeEnergyThreshold n r δ / 2)) := by
            simp only [complexDiskLatticeNodeTailCount, Nat.cast_mul,
              Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add]
            ring
      _ ≤ δ := hscalar
  exact le_trans (sub_le_sub_left hledger 1) hprob

end

end MMNNTrain
