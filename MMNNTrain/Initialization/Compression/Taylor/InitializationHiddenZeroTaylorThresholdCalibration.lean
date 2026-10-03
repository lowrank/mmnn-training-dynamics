import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenZeroTaylorFiniteUnionTail

/-!
An explicit scalar calibration for the finite union of zeroth-order
source-rescaled hidden Taylor tails.  This file does not address positive
Taylor orders, complex disks, or a degree schedule.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The logarithmic threshold that allocates failure budget `δ` over the
finite family of zeroth-order hidden Taylor rows. -/
def initializationHiddenZeroTaylorThreshold (r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt ((8 / 3 : ℝ) * Real.log (4 * (r : ℝ) / δ))

/-- The trainable-Gaussian contribution to a zeroth-order hidden row is
bounded by the common width-free exponent. -/
private theorem hiddenZeroTaylor_trainableTail_le_commonExponent
    {n : ℕ} (hn : n ≠ 0) (ε : ℝ) :
    2 * Real.exp (-(ε / 2) ^ 2 / (2 * (trainableVariance n : ℝ))) ≤
      2 * Real.exp (-3 * ε ^ 2 / 8) := by
  rw [trainableVariance_coe]
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    have hnReal : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    have hnOne : 1 ≤ (n : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
    field_simp
    nlinarith
  · norm_num

/-- The uniform fixed-block contribution to a zeroth-order hidden row has
the same common exponent exactly. -/
private theorem hiddenZeroTaylor_uniformTail_eq_commonExponent
    (ε : ℝ) :
    2 * Real.exp (-(ε / 2) ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) =
      2 * Real.exp (-3 * ε ^ 2 / 8) := by
  congr 2
  norm_num [NNReal.coe_div]
  ring

/-- At the logarithmic threshold, the common zeroth-order row exponent is
the reciprocal finite-union budget. -/
private theorem hiddenZeroTaylor_commonExponent_eq_failureShare
    {r : ℕ} (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (r : ℝ)) :
    Real.exp (-3 * initializationHiddenZeroTaylorThreshold r δ ^ 2 / 8) =
      δ / (4 * (r : ℝ)) := by
  have hrReal : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hratioPos : 0 < 4 * (r : ℝ) / δ := by
    positivity
  have hratioOne : 1 ≤ 4 * (r : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have hlog : 0 ≤ Real.log (4 * (r : ℝ) / δ) :=
    Real.log_nonneg hratioOne
  have hrad : 0 ≤ (8 / 3 : ℝ) * Real.log (4 * (r : ℝ) / δ) := by
    exact mul_nonneg (by norm_num) hlog
  rw [initializationHiddenZeroTaylorThreshold, Real.sq_sqrt hrad]
  rw [show -3 * ((8 / 3 : ℝ) * Real.log (4 * (r : ℝ) / δ)) / 8 =
      -Real.log (4 * (r : ℝ) / δ) by ring]
  rw [Real.exp_neg, Real.exp_log hratioPos]
  field_simp

/-- When `δ` is at most the raw finite-union prefactor, the logarithmic
threshold gives the requested zeroth-order hidden-row failure budget. -/
private theorem initialization_hiddenZeroTaylorFiniteUnion_absTail_measure_le_of_le_prefactor
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (r : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationHiddenZeroTaylorAbsTailEvent n r
        (initializationHiddenZeroTaylorThreshold r δ)) ≤ δ := by
  have hε : 0 ≤ initializationHiddenZeroTaylorThreshold r δ :=
    Real.sqrt_nonneg _
  have hcommon := hiddenZeroTaylor_commonExponent_eq_failureShare hr hδ hδle
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationHiddenZeroTaylorAbsTailEvent n r
          (initializationHiddenZeroTaylorThreshold r δ)) ≤
        ∑ _i : Fin r,
          (2 * Real.exp (-(initializationHiddenZeroTaylorThreshold r δ / 2) ^ 2 /
            (2 * (trainableVariance n : ℝ))) +
          2 * Real.exp (-(initializationHiddenZeroTaylorThreshold r δ / 2) ^ 2 /
            (2 * ((1 / 3 : ℝ≥0) : ℝ)))) :=
      initialization_hiddenZeroTaylorFiniteUnion_absTail_measure_le n r hn hε
    _ ≤ ∑ _i : Fin r,
        4 * Real.exp (-3 * initializationHiddenZeroTaylorThreshold r δ ^ 2 / 8) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        2 * Real.exp (-(initializationHiddenZeroTaylorThreshold r δ / 2) ^ 2 /
            (2 * (trainableVariance n : ℝ))) +
          2 * Real.exp (-(initializationHiddenZeroTaylorThreshold r δ / 2) ^ 2 /
            (2 * ((1 / 3 : ℝ≥0) : ℝ))) ≤
            2 * Real.exp (-3 * initializationHiddenZeroTaylorThreshold r δ ^ 2 / 8) +
              2 * Real.exp (-3 * initializationHiddenZeroTaylorThreshold r δ ^ 2 / 8) := by
          rw [hiddenZeroTaylor_uniformTail_eq_commonExponent]
          exact add_le_add
            (hiddenZeroTaylor_trainableTail_le_commonExponent hn _) le_rfl
        _ = 4 * Real.exp (-3 * initializationHiddenZeroTaylorThreshold r δ ^ 2 / 8) := by
          ring
    _ = (r : ℝ) *
        (4 * Real.exp (-3 * initializationHiddenZeroTaylorThreshold r δ ^ 2 / 8)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    _ = δ := by
      rw [hcommon]
      have hrReal : 0 < (r : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hr
      field_simp

/-- The explicit zeroth-order hidden Taylor threshold has failure probability
at most `δ` across all hidden rows.  The large-`δ` branch uses only that the
initialization law is a probability measure. -/
theorem initialization_hiddenZeroTaylorFiniteUnion_absTail_measure_le_calibrated
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationHiddenZeroTaylorAbsTailEvent n r
        (initializationHiddenZeroTaylorThreshold r δ)) ≤ δ := by
  by_cases hδle : δ ≤ 4 * (r : ℝ)
  · exact initialization_hiddenZeroTaylorFiniteUnion_absTail_measure_le_of_le_prefactor
      n r hn hr hδ hδle
  · have hlarge : 4 * (r : ℝ) ≤ δ :=
      le_of_lt (lt_of_not_ge hδle)
    have hrOne : 1 ≤ (r : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    calc
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationHiddenZeroTaylorAbsTailEvent n r
            (initializationHiddenZeroTaylorThreshold r δ)) ≤ 1 :=
        measureReal_le_one
      _ ≤ δ := by nlinarith

end

end MMNNTrain
