import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowEnergyTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowTruncatedFourthHoeffding

/-!
# Direction-uniform removal of outer-row fourth-power truncation

The tracked all-row energy tail controls every row's Euclidean norm. Hence
one event, independent of direction, makes the fixed-direction Hoeffding
truncation inactive simultaneously for all unit directions.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Failure probability of the direction-uniform row cap, inherited from the
existing coordinate Gaussian union bound. -/
theorem initializationOuterRowUniformTruncationEvent_measureReal_le
    (n r : ℕ) (hr : r ≠ 0) (T : ℝ) (hT : 0 ≤ T) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (allOuterWeightRowEnergyTailEvent n r (T ^ 2)) ≤
      2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * T ^ 2 / 2)) := by
  exact initialization_allOuterWeight_row_energy_tail_measureReal_le_two_mul_n_mul_r_mul_exp
    n r hr (sq_nonneg T)

/-- Outside the all-row energy tail, every unit-direction projection of every
initialized outer-weight row has magnitude at most `T`. -/
theorem initializationOuterRowProjection_abs_le_of_not_mem_energyTail
    (n r : ℕ) (T : ℝ) (hT : 0 ≤ T)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∉ allOuterWeightRowEnergyTailEvent n r (T ^ 2))
    (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1) (k : Fin n) :
    |initializationOuterWeightProjectedRowVector n r w z k| ≤ T := by
  have hk : ¬ T ^ 2 ≤ ∑ i, z (.outerWeight k i : InitializationCoordinate n r) ^ 2 := by
    intro h
    apply hz
    exact Set.mem_iUnion.mpr ⟨k, h⟩
  have hrow : ∑ i, z (.outerWeight k i : InitializationCoordinate n r) ^ 2 ≤ T ^ 2 :=
    le_of_lt (lt_of_not_ge hk)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    w (fun i ↦ z (.outerWeight k i : InitializationCoordinate n r))
  have hprojection :
      (initializationOuterWeightProjectedRowVector n r w z k) ^ 2 ≤ T ^ 2 := by
    calc
      _ ≤ (∑ i, w i ^ 2) *
          (∑ i, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) := by
        simpa only [initializationOuterWeightProjectedRowVector,
          outerWeightRowLinearFunctional, initializationOuterWeightRowVector] using hcs
      _ = ∑ i, z (.outerWeight k i : InitializationCoordinate n r) ^ 2 := by
        rw [hw, one_mul]
      _ ≤ T ^ 2 := hrow
  have habs : |initializationOuterWeightProjectedRowVector n r w z k| ^ 2 ≤ T ^ 2 := by
    simpa only [sq_abs] using hprojection
  exact (sq_le_sq₀ (abs_nonneg _) hT).mp habs

/-- On the direction-independent good event, the complete fourth-power sum
is exactly the truncated sum for every unit direction. -/
theorem initializationOuterRowProjection_sum_fourth_eq_truncated_of_not_mem_energyTail
    (n r : ℕ) (T : ℝ) (hT : 0 ≤ T)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∉ allOuterWeightRowEnergyTailEvent n r (T ^ 2))
    (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    (∑ k : Fin n, initializationOuterWeightProjectedRowVector n r w z k ^ 4) =
      ∑ k : Fin n, outerRowTruncatedFourth T
        (initializationOuterWeightProjectedRowVector n r w z k) := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [outerRowTruncatedFourth,
    if_pos (initializationOuterRowProjection_abs_le_of_not_mem_energyTail
      n r T hT hz w hw k)]

#print axioms initializationOuterRowProjection_sum_fourth_eq_truncated_of_not_mem_energyTail

end

end MMNNTrain
