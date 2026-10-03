import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeEnergyMeshCardinalityTail

/-!
Scalar logarithmic calibration for the cardinality-compressed complex disk
lattice ledger.  It deliberately stays in real numbers: translating this
closed scalar estimate through `ENNReal.ofReal` is a separate order-theoretic
step, not part of the analytic calculation.
-/

namespace MMNNTrain

noncomputable section

/-- The number of complex node-row tails in the cardinality-compressed disk
lattice ledger. -/
def complexDiskLatticeNodeTailCount (r N : ℕ) : ℕ :=
  4 * (N + 1) ^ 2 * r

/-- A node threshold that assigns half of a failure budget to the complex
lattice nodes, retaining the exact `exp (2 R) / 3` variance proxy. -/
def complexDiskLatticeNodeThreshold (r : ℕ) (R : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt ((8 / 3 : ℝ) * Real.exp (2 * R) *
    Real.log (8 * (complexDiskLatticeNodeTailCount r N : ℝ) / δ))

/-- A row-energy threshold that assigns the other half of a failure budget to
the all-hidden-row energy tail. -/
def complexDiskLatticeEnergyThreshold (n r : ℕ) (δ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * Real.log (4 * (r : ℝ) * (n : ℝ) / δ)

/-- The node calibration is strictly positive under its strict logarithmic
side condition. -/
theorem complexDiskLatticeNodeThreshold_pos
    (r : ℕ) (R : ℝ) (N : ℕ) (hr : r ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ < 8 * (complexDiskLatticeNodeTailCount r N : ℝ)) :
    0 < complexDiskLatticeNodeThreshold r R N δ := by
  have hrPos : 0 < r := Nat.pos_of_ne_zero hr
  have hcountPosNat : 0 < complexDiskLatticeNodeTailCount r N := by
    unfold complexDiskLatticeNodeTailCount
    positivity
  have hcountPos : 0 < (complexDiskLatticeNodeTailCount r N : ℝ) := by
    exact_mod_cast hcountPosNat
  have hratio : 1 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ) / δ := by
    apply (lt_div_iff₀ hδ).mpr
    simpa using hnodeBudget
  unfold complexDiskLatticeNodeThreshold
  apply Real.sqrt_pos.2
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.log_pos hratio)

/-- The all-row energy calibration is nonnegative under its weak logarithmic
side condition. -/
theorem complexDiskLatticeEnergyThreshold_nonneg
    (n r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (henergyBudget : δ ≤ 4 * (r : ℝ) * (n : ℝ)) :
    0 ≤ complexDiskLatticeEnergyThreshold n r δ := by
  have hratio : 1 ≤ 4 * (r : ℝ) * (n : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa using henergyBudget
  unfold complexDiskLatticeEnergyThreshold
  exact mul_nonneg (by norm_num) (Real.log_nonneg hratio)

/-- Under the natural logarithm-domain side conditions, the calibrated node
and energy thresholds make the real cardinality-compressed complex lattice
ledger no larger than `δ`. -/
theorem complexDiskLattice_cardinality_real_failure_le
    (n r : ℕ) (R : ℝ) (N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ ≤ 4 * (r : ℝ) * (n : ℝ)) :
    (complexDiskLatticeNodeTailCount r N : ℝ) *
        (4 * Real.exp (-(complexDiskLatticeNodeThreshold r R N δ / 2) ^ 2 /
          (2 * (Real.exp (2 * R) / 3)))) +
      2 * (r : ℝ) * (n : ℝ) *
        Real.exp (-(3 * complexDiskLatticeEnergyThreshold n r δ / 2)) ≤ δ := by
  have hrPos : 0 < r := Nat.pos_of_ne_zero hr
  have hnPos : 0 < n := Nat.pos_of_ne_zero hn
  have hcountPosNat : 0 < complexDiskLatticeNodeTailCount r N := by
    unfold complexDiskLatticeNodeTailCount
    positivity
  have hcountPos : 0 < (complexDiskLatticeNodeTailCount r N : ℝ) := by
    exact_mod_cast hcountPosNat
  have hnodeRatioPos : 0 <
      8 * (complexDiskLatticeNodeTailCount r N : ℝ) / δ := by
    positivity
  have hnodeRatioOne : 1 <
      8 * (complexDiskLatticeNodeTailCount r N : ℝ) / δ := by
    apply (lt_div_iff₀ hδ).mpr
    simpa using hnodeBudget
  have hnodeLogPos : 0 <
      Real.log (8 * (complexDiskLatticeNodeTailCount r N : ℝ) / δ) :=
    Real.log_pos hnodeRatioOne
  have hnodeRadPos : 0 < (8 / 3 : ℝ) * Real.exp (2 * R) *
      Real.log (8 * (complexDiskLatticeNodeTailCount r N : ℝ) / δ) := by
    positivity
  have hnodeSq : complexDiskLatticeNodeThreshold r R N δ ^ 2 =
      (8 / 3 : ℝ) * Real.exp (2 * R) *
        Real.log (8 * (complexDiskLatticeNodeTailCount r N : ℝ) / δ) := by
    unfold complexDiskLatticeNodeThreshold
    exact Real.sq_sqrt hnodeRadPos.le
  have hnodeExp : Real.exp
      (-(complexDiskLatticeNodeThreshold r R N δ / 2) ^ 2 /
        (2 * (Real.exp (2 * R) / 3))) =
      δ / (8 * (complexDiskLatticeNodeTailCount r N : ℝ)) := by
    rw [show
      -(complexDiskLatticeNodeThreshold r R N δ / 2) ^ 2 /
          (2 * (Real.exp (2 * R) / 3)) =
        -Real.log (8 * (complexDiskLatticeNodeTailCount r N : ℝ) / δ) by
          rw [div_pow, hnodeSq]
          field_simp [Real.exp_ne_zero]
          ring]
    rw [Real.exp_neg, Real.exp_log hnodeRatioPos]
    field_simp
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hrPos
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have henergyNonneg : 0 ≤ complexDiskLatticeEnergyThreshold n r δ :=
    complexDiskLatticeEnergyThreshold_nonneg n r hδ henergyBudget
  have henergyRatioPos : 0 < 4 * (r : ℝ) * (n : ℝ) / δ := by
    positivity
  have henergyExp : Real.exp
      (-(3 * complexDiskLatticeEnergyThreshold n r δ / 2)) =
      δ / (4 * (r : ℝ) * (n : ℝ)) := by
    rw [show -(3 * complexDiskLatticeEnergyThreshold n r δ / 2) =
        -Real.log (4 * (r : ℝ) * (n : ℝ) / δ) by
          unfold complexDiskLatticeEnergyThreshold
          ring]
    rw [Real.exp_neg, Real.exp_log henergyRatioPos]
    field_simp
  calc
    (complexDiskLatticeNodeTailCount r N : ℝ) *
        (4 * Real.exp (-(complexDiskLatticeNodeThreshold r R N δ / 2) ^ 2 /
          (2 * (Real.exp (2 * R) / 3)))) +
      2 * (r : ℝ) * (n : ℝ) *
        Real.exp (-(3 * complexDiskLatticeEnergyThreshold n r δ / 2)) =
        (complexDiskLatticeNodeTailCount r N : ℝ) *
          (4 * (δ / (8 * (complexDiskLatticeNodeTailCount r N : ℝ)))) +
        2 * (r : ℝ) * (n : ℝ) *
          (δ / (4 * (r : ℝ) * (n : ℝ))) := by rw [hnodeExp, henergyExp]
    _ = δ := by
      field_simp [hcountPos.ne', hrReal.ne', hnReal.ne']
      ring
    _ ≤ δ := by linarith

end

end MMNNTrain
