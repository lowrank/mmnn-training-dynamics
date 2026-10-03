import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowTruncatedFourthHoeffding
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergySharp

/-!
# Fixed-direction fourth-power tails on the explicit sphere grid

Every direction in the existing normalized grid is deterministic. The
truncated-fourth Hoeffding bound can therefore be unioned over this grid
without conditioning on the sampled outer matrix.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A finite-net point whose truncated projected fourth moment exceeds the
fixed-direction Gaussian mean plus `ε`. -/
def initializationOuterRowTruncatedFourthFiniteNetBadEvent
    (n r : ℕ) (T ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  ⋃ u : finiteUnitSphereGridIndex r,
    {z | (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε ≤
      ∑ k, outerRowTruncatedFourth T
        (initializationOuterWeightProjectedRowVector n r
          (finiteUnitSphereGridFunction r u) z k)}

/-- The explicit finite grid costs only its cardinality times the
fixed-direction Hoeffding tail. -/
theorem initializationOuterRowTruncatedFourthFiniteNetBadEvent_measureReal_le
    (n r : ℕ) (hr : 0 < r) (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterRowTruncatedFourthFiniteNetBadEvent n r T ε) ≤
      (((8 * r + 1) ^ r : ℕ) : ℝ) *
        Real.exp (-ε ^ 2 /
          (2 * (n : ℝ) *
            (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let q : ℝ := Real.exp (-ε ^ 2 /
    (2 * (n : ℝ) * (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ)))
  have hfixed (u : finiteUnitSphereGridIndex r) :
      μ.real {z | (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε ≤
        ∑ k, outerRowTruncatedFourth T
          (initializationOuterWeightProjectedRowVector n r
            (finiteUnitSphereGridFunction r u) z k)} ≤ q := by
    exact initializationOuterWeightProjectedRowVector_truncatedFourth_tail
      n r (Nat.ne_of_gt hr) (finiteUnitSphereGridFunction r u)
      (finiteUnitSphereGridFunction_unit u) T ε hT hε
  calc
    μ.real (initializationOuterRowTruncatedFourthFiniteNetBadEvent n r T ε) ≤
        ∑ u : finiteUnitSphereGridIndex r,
          μ.real {z | (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε ≤
            ∑ k, outerRowTruncatedFourth T
              (initializationOuterWeightProjectedRowVector n r
                (finiteUnitSphereGridFunction r u) z k)} := by
          exact measureReal_iUnion_fintype_le _
    _ ≤ ∑ _u : finiteUnitSphereGridIndex r, q :=
      Finset.sum_le_sum fun u _ ↦ hfixed u
    _ = (Fintype.card (finiteUnitSphereGridIndex r) : ℝ) * q := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((8 * r + 1) ^ r : ℕ) : ℝ) * q := by
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast finiteUnitSphereGridIndex_card_le r) (Real.exp_nonneg _)

#print axioms initializationOuterRowTruncatedFourthFiniteNetBadEvent_measureReal_le

end

end MMNNTrain
