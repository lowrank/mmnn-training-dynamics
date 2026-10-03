import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockUnitIntervalMeshEnergyTail

/-!
Scalar calibration for the concrete real unit-interval mesh event.

The node threshold is sized for a declared largest selected order `M`; the
row-energy threshold is independent of that order.  No asymptotic degree or
mesh-rate claim is made here: downstream users must supply the finite set of
orders and the mesh size they actually use.
-/

namespace MMNNTrain

open scoped ENNReal

noncomputable section

/-- A common node threshold for a mesh with `N + 1` sites, `r` hidden rows,
and selected orders bounded by `M`. -/
def initializationUnitIntervalMeshEnergyNodeThreshold
    (N r s M : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt ((2 * (4 : ℝ) ^ M / 3) *
    Real.log (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ))

/-- The all-row energy threshold which reserves half of the failure budget. -/
def initializationUnitIntervalMeshEnergyRowThreshold
    (n r : ℕ) (δ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * Real.log (4 * (r : ℝ) * (n : ℝ) / δ)

/-- Strict node-budget slack makes the common node threshold positive, as
required by the finite Gaussian node-tail theorem. -/
theorem initializationUnitIntervalMeshEnergy_nodeThreshold_pos
    (N r s M : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδlt : δ < 4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ)) :
    0 < initializationUnitIntervalMeshEnergyNodeThreshold N r s M δ := by
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hsPos : 0 < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hratioOne : 1 <
      4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ := by
    apply (lt_div_iff₀ hδ).mpr
    simpa only [one_mul] using hδlt
  unfold initializationUnitIntervalMeshEnergyNodeThreshold
  apply Real.sqrt_pos.2
  apply mul_pos
  · positivity
  · exact Real.log_pos hratioOne

/-- The row-energy threshold is nonnegative whenever its finite-union
logarithm is at least zero. -/
theorem initializationUnitIntervalMeshEnergy_rowThreshold_nonneg
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (r : ℝ) * (n : ℝ)) :
    0 ≤ initializationUnitIntervalMeshEnergyRowThreshold n r δ := by
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hratioOne : 1 ≤ 4 * (r : ℝ) * (n : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_mul] using hδle
  unfold initializationUnitIntervalMeshEnergyRowThreshold
  exact mul_nonneg (by norm_num) (Real.log_nonneg hratioOne)

/-- At its explicit logarithmic threshold, the all-row energy tail is exactly
one half of the requested failure budget. -/
theorem initializationUnitIntervalMeshEnergy_rowTail_eq_half_failureBudget
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    2 * (r : ℝ) * (n : ℝ) *
        Real.exp (-(3 * initializationUnitIntervalMeshEnergyRowThreshold n r δ / 2)) =
      δ / 2 := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hratioPos : 0 < 4 * (r : ℝ) * (n : ℝ) / δ := by positivity
  rw [initializationUnitIntervalMeshEnergyRowThreshold]
  rw [show -(3 * ((2 / 3 : ℝ) * Real.log (4 * (r : ℝ) * (n : ℝ) / δ)) / 2) =
      -Real.log (4 * (r : ℝ) * (n : ℝ) / δ) by ring]
  rw [Real.exp_neg, Real.exp_log hratioPos]
  field_simp
  norm_num

/-- The common node threshold has at least the logarithmic Gaussian exponent
at every selected order below the declared cutoff `M`. -/
theorem initializationUnitIntervalMeshEnergy_nodeExponent_ge_log
    (N r s M m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ))
    (hm : m ≤ M) :
    Real.log (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ) ≤
      initializationUnitIntervalMeshEnergyNodeThreshold N r s M δ ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3)) := by
  have hNpos : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hsPos : 0 < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hratioPos : 0 <
      4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ := by
    positivity
  have hratioOne : 1 ≤
      4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_mul] using hδle
  have hlog : 0 ≤
      Real.log (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ) :=
    Real.log_nonneg hratioOne
  have hpow : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ M :=
    pow_le_pow_right₀ (by norm_num) hm
  have hscale : 2 * ((4 : ℝ) ^ m / 3) ≤ 2 * ((4 : ℝ) ^ M / 3) := by
    calc
      2 * ((4 : ℝ) ^ m / 3) = (2 / 3 : ℝ) * (4 : ℝ) ^ m := by ring
      _ ≤ (2 / 3 : ℝ) * (4 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 2 * ((4 : ℝ) ^ M / 3) := by ring
  have hdenpos : 0 < 2 * ((4 : ℝ) ^ m / 3) := by positivity
  have hscaleRatio : 1 ≤
      (2 * ((4 : ℝ) ^ M / 3)) / (2 * ((4 : ℝ) ^ m / 3)) := by
    rw [le_div_iff₀ hdenpos]
    nlinarith [hscale]
  have hrad : 0 ≤ (2 * ((4 : ℝ) ^ M / 3)) *
      Real.log (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ) := by
    positivity
  have hrad' : 0 ≤ 2 * (4 : ℝ) ^ M / 3 *
      Real.log (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ) := by
    nlinarith [hrad]
  rw [initializationUnitIntervalMeshEnergyNodeThreshold, Real.sq_sqrt hrad']
  calc
    Real.log (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ) =
        1 * Real.log (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ) := by
      ring
    _ ≤ ((2 * ((4 : ℝ) ^ M / 3)) / (2 * ((4 : ℝ) ^ m / 3))) *
        Real.log (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ) :=
      mul_le_mul_of_nonneg_right hscaleRatio hlog
    _ = 2 * (4 : ℝ) ^ M / 3 *
        Real.log (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ) /
        (2 * ((4 : ℝ) ^ m / 3)) := by ring

/-- Each selected node tail consumes at most its equal share of the node half
of the failure budget under the common explicit threshold. -/
theorem initializationUnitIntervalMeshEnergy_nodeTail_le_failureShare
    (N r s M m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ))
    (hm : m ≤ M) :
    2 * Real.exp (-initializationUnitIntervalMeshEnergyNodeThreshold N r s M δ ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))) ≤
      δ / (2 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ)) := by
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hsPos : 0 < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hratioPos : 0 <
      4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ := by
    positivity
  have hexponent := initializationUnitIntervalMeshEnergy_nodeExponent_ge_log
    N r s M m hr hs hδ hδle hm
  have hneg : -initializationUnitIntervalMeshEnergyNodeThreshold N r s M δ ^ 2 /
      (2 * ((4 : ℝ) ^ m / 3)) =
      -(initializationUnitIntervalMeshEnergyNodeThreshold N r s M δ ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))) := by
    ring
  rw [hneg]
  calc
    2 * Real.exp (-(initializationUnitIntervalMeshEnergyNodeThreshold N r s M δ ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3)))) ≤
        2 * Real.exp (-Real.log
          (4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ) / δ)) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.exp_le_exp.mpr (neg_le_neg hexponent)
      · norm_num
    _ = δ / (2 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (s : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hratioPos]
      field_simp
      ring

/-- Summing the equal node shares over the finite mesh, rows, and selected
orders consumes at most half of `δ`. -/
theorem initializationUnitIntervalMeshEnergy_nodeUnion_le_half_failureBudget
    (N r M : ℕ) (orders : Finset ℕ) (hr : r ≠ 0) (horders : orders.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (orders.card : ℝ))
    (hcutoff : ∀ m ∈ orders, m ≤ M) :
    ((N + 1 : ℕ) : ℝ) * (r : ℝ) *
        (∑ m : {m // m ∈ orders},
          2 * Real.exp (-initializationUnitIntervalMeshEnergyNodeThreshold
            N r orders.card M δ ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) ≤
      δ / 2 := by
  have hcard : orders.card ≠ 0 := Finset.card_ne_zero.mpr horders
  have hNpos : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hcardPos : 0 < (orders.card : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hcard
  calc
    ((N + 1 : ℕ) : ℝ) * (r : ℝ) *
        (∑ m : {m // m ∈ orders},
          2 * Real.exp (-initializationUnitIntervalMeshEnergyNodeThreshold
            N r orders.card M δ ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) ≤
        ((N + 1 : ℕ) : ℝ) * (r : ℝ) *
          (∑ _m : {m // m ∈ orders},
            δ / (2 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (orders.card : ℝ))) := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro m _
        exact initializationUnitIntervalMeshEnergy_nodeTail_le_failureShare
          N r orders.card M m.1 hr hcard hδ hδle (hcutoff m.1 m.2)
      · positivity
    _ = δ / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp

/-- The real finite ledger used by the concrete mesh event is at most `δ`
under the explicit node and row thresholds. -/
theorem initializationUnitIntervalMeshEnergy_realLedger_le_failureBudget
    (n r N M : ℕ) (orders : Finset ℕ)
    (hn : n ≠ 0) (hr : r ≠ 0) (horders : orders.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeδle : δ ≤ 4 * ((N + 1 : ℕ) : ℝ) * (r : ℝ) * (orders.card : ℝ))
    (hcutoff : ∀ m ∈ orders, m ≤ M) :
    ((N + 1 : ℕ) : ℝ) * (r : ℝ) *
        (∑ m : {m // m ∈ orders},
          2 * Real.exp (-initializationUnitIntervalMeshEnergyNodeThreshold
            N r orders.card M δ ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) +
      2 * (r : ℝ) * (n : ℝ) *
        Real.exp (-(3 * initializationUnitIntervalMeshEnergyRowThreshold n r δ / 2)) ≤
      δ := by
  have hnode := initializationUnitIntervalMeshEnergy_nodeUnion_le_half_failureBudget
    N r M orders hr horders hδ hnodeδle hcutoff
  have henergy := initializationUnitIntervalMeshEnergy_rowTail_eq_half_failureBudget
    n r hn hr hδ
  linarith

end

end MMNNTrain
