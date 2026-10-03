import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowEnergyChiSquareTail
import MMNNTrain.Scaffold.Probability.Concentration.HilbertBernstein

/-!
# Uniform moments of initialized outer-row energy

The exact chi-square Laplace transform gives a rank-uniform exponential moment
at a fixed positive argument.  Its power-series terms then yield all-order
factorial moment bounds without differentiating the transform.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- At every positive hidden rank, the squared norm of one initialized
outer-weight row has a uniformly bounded exponential moment. -/
theorem initializationOuterWeightRowEnergy_integral_exp_half_le_two
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) :
    ∫ z, Real.exp
      ((∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) / 2)
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let q : ℝ := 1 - 1 / (3 * (r : ℝ))
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hrone : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
  have hden : (3 : ℝ) ≤ 3 * (r : ℝ) := by nlinarith
  have hdiv : 1 / (3 * (r : ℝ)) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hden
  have hq_lower : (2 : ℝ) / 3 ≤ q := by dsimp [q]; linarith
  have hq : 0 < q := by linarith
  have hvariance : (outerWeightVariance r : ℝ) = 1 / (3 * (r : ℝ)) :=
    outerWeightVariance_coe r
  have hcv : (1 : ℝ) * (outerWeightVariance r : ℝ) < 1 := by
    rw [hvariance]
    linarith
  have hmgf := initializationOuterWeightRowEnergy_integral_exp_div_two n r k 1 hcv
  have hformula :
      ∫ z, Real.exp
        ((∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) / 2)
        ∂μ = (Real.sqrt q)⁻¹ ^ r := by
    simpa [μ, q, hvariance] using hmgf
  have hbase : (2 : ℝ) / 3 ≤ q ^ r := by
    have hBernoulli := one_add_mul_sub_le_pow
      (a := q) (show -1 ≤ q by linarith) r
    have hlin : 1 + (r : ℝ) * (q - 1) = (2 : ℝ) / 3 := by
      dsimp [q]
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
      field_simp [hrne]
      <;> ring
    rw [hlin] at hBernoulli
    exact hBernoulli
  have hfactor_sq : ((Real.sqrt q)⁻¹ ^ r) ^ 2 = (q ^ r)⁻¹ := by
    have hInvSq : (Real.sqrt q)⁻¹ ^ 2 = q⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hq.le]
    calc
      ((Real.sqrt q)⁻¹ ^ r) ^ 2 = ((Real.sqrt q)⁻¹) ^ (r * 2) := by rw [← pow_mul]
      _ = (((Real.sqrt q)⁻¹) ^ 2) ^ r := by rw [Nat.mul_comm, pow_mul]
      _ = (q⁻¹) ^ r := congrArg (fun x : ℝ ↦ x ^ r) hInvSq
      _ = (q ^ r)⁻¹ := by rw [inv_pow]
  have hfactor_sq_le : ((Real.sqrt q)⁻¹ ^ r) ^ 2 ≤ 2 := by
    rw [hfactor_sq]
    calc
      (q ^ r)⁻¹ = 1 / (q ^ r) := by simp
      _ ≤ 1 / ((2 : ℝ) / 3) :=
        one_div_le_one_div_of_le (by norm_num) hbase
      _ ≤ 2 := by norm_num
  have hfactor_nonneg : 0 ≤ (Real.sqrt q)⁻¹ ^ r := by positivity
  have hfactor_le : (Real.sqrt q)⁻¹ ^ r ≤ 2 := by nlinarith
  rw [hformula]
  exact hfactor_le

private theorem outerWeightVariance_lt_one_of_pos_rank
    (r : ℕ) (hr : r ≠ 0) : (outerWeightVariance r : ℝ) < 1 := by
  rw [outerWeightVariance_coe]
  have hrone : (1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (r : ℝ))]
  nlinarith

private theorem initializationOuterWeightRowEnergy_exp_norm_integrable_and_bound
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) :
    Integrable
        (fun z : InitializationCoordinate n r → ℝ ↦
          Real.exp ((1 / 2 : ℝ) *
            ‖∑ i : Fin r, z (.outerWeight k i) ^ 2‖))
        (initializationProbabilitySpace n r) ∧
      ∫ z, Real.exp ((1 / 2 : ℝ) *
        ‖∑ i : Fin r, z (.outerWeight k i) ^ 2‖)
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) ≤ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ ∑ i : Fin r, z (.outerWeight k i) ^ 2
  have hcv : (1 : ℝ) * (outerWeightVariance r : ℝ) < 1 := by
    simpa using outerWeightVariance_lt_one_of_pos_rank r hr
  have hexp := initializationOuterWeightRowEnergy_integrable_exp_div_two n r k 1 hcv
  have hExpBound := initializationOuterWeightRowEnergy_integral_exp_half_le_two n r hr k
  have henergy_nonneg (z : InitializationCoordinate n r → ℝ) : 0 ≤ energy z :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hExpNormEq :
      (fun z ↦ Real.exp ((1 / 2 : ℝ) * ‖energy z‖)) =
        (fun z ↦ Real.exp (energy z / 2)) := by
    funext z
    rw [Real.norm_eq_abs, abs_of_nonneg (henergy_nonneg z)]
    congr 1
    ring
  constructor
  · have hEq :
      (fun z ↦ Real.exp ((1 / 2 : ℝ) * ‖energy z‖)) =
        (fun z ↦ Real.exp
          ((∑ i : Fin r, z (.outerWeight k i) ^ 2) / 2)) := by
      funext z
      rw [Real.norm_eq_abs, abs_of_nonneg (henergy_nonneg z)]
      congr 1
      dsimp [energy]
      ring
    rw [hEq]
    simpa [energy] using hexp
  · change ∫ z, Real.exp ((1 / 2 : ℝ) * ‖energy z‖) ∂μ ≤ 2
    rw [hExpNormEq]
    simpa [μ, energy] using hExpBound

/-- All polynomial moments of a positive-rank initialized outer-row energy
exist; this is the exponential-integrability input used for the quantitative
moment bound below. -/
theorem initializationOuterWeightRowEnergy_integrable_pow
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) (p : ℕ) :
    Integrable
      (fun z : InitializationCoordinate n r → ℝ ↦
        (∑ i : Fin r, z (.outerWeight k i) ^ 2) ^ p)
      (initializationProbabilitySpace n r) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ ∑ i : Fin r, z (.outerWeight k i) ^ 2
  have hcv : (1 : ℝ) * (outerWeightVariance r : ℝ) < 1 := by
    simpa using outerWeightVariance_lt_one_of_pos_rank r hr
  have hExpNorm := initializationOuterWeightRowEnergy_exp_norm_integrable_and_bound n r hr k
  have henergyMeas : Measurable energy := by fun_prop
  have hmom := integrable_norm_pow_and_integral_le_of_exp_norm μ energy p
    (t := 1 / 2) (K := 2) (by norm_num) henergyMeas.aestronglyMeasurable
    hExpNorm.1 hExpNorm.2
  have henergy_nonneg (z : InitializationCoordinate n r → ℝ) : 0 ≤ energy z :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hnorm : (fun z ↦ ‖energy z‖ ^ p) = (fun z ↦ energy z ^ p) := by
    funext z
    rw [Real.norm_eq_abs, abs_of_nonneg (henergy_nonneg z)]
  rw [← hnorm]
  exact hmom.1

/-- A convenient factorial bound for every positive-rank outer-row energy
moment. The constants are uniform in both width and rank. -/
theorem initializationOuterWeightRowEnergy_integral_pow_le_factorial_mul_pow
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) (p : ℕ) :
    ∫ z, (∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) ^ p
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤
        (p.factorial : ℝ) * 2 ^ (p + 1) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ ∑ i : Fin r, z (.outerWeight k i) ^ 2
  have hcv : (1 : ℝ) * (outerWeightVariance r : ℝ) < 1 := by
    simpa using outerWeightVariance_lt_one_of_pos_rank r hr
  have hExpNorm := initializationOuterWeightRowEnergy_exp_norm_integrable_and_bound n r hr k
  have henergyMeas : Measurable energy := by fun_prop
  have hmom := integrable_norm_pow_and_integral_le_of_exp_norm μ energy p
    (t := 1 / 2) (K := 2) (by norm_num) henergyMeas.aestronglyMeasurable
    hExpNorm.1 hExpNorm.2
  have henergy_nonneg (z : InitializationCoordinate n r → ℝ) : 0 ≤ energy z :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  calc
    ∫ z, energy z ^ p ∂μ = ∫ z, ‖energy z‖ ^ p ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (henergy_nonneg z)]
    _ ≤ (p.factorial : ℝ) * (2 : ℝ) ^ p * 2 := by
      simpa using hmom.2
    _ = (p.factorial : ℝ) * 2 ^ (p + 1) := by rw [pow_succ]; ring

/-- The energy moments satisfy the standard `p! σ² L^(p-2) / 2` form with
uniform choices `σ² = 32` and `L = 4` for every `p ≥ 2`. -/
theorem initializationOuterWeightRowEnergy_moment_bernstein_bound
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) (p : ℕ) (hp : 2 ≤ p) :
    ∫ z, (∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) ^ p
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤
        (p.factorial : ℝ) * 32 * 4 ^ (p - 2) / 2 := by
  have hmoment := initializationOuterWeightRowEnergy_integral_pow_le_factorial_mul_pow
    n r hr k p
  have hporder : p + 1 ≤ 2 * p := by omega
  have hpow : (2 : ℝ) ^ (p + 1) ≤ 4 ^ p := by
    calc
      (2 : ℝ) ^ (p + 1) ≤ 2 ^ (2 * p) := pow_le_pow_right₀ (by norm_num) hporder
      _ = ((2 : ℝ) ^ 2) ^ p := by rw [pow_mul]
      _ = 4 ^ p := by norm_num
  have hmoment' :
      ∫ z, (∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) ^ p
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤
          (p.factorial : ℝ) * 4 ^ p := by
    exact hmoment.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hpower : (4 : ℝ) ^ p = 16 * 4 ^ (p - 2) := by
    have hdecomp : p = (p - 2) + 2 := by omega
    rw [hdecomp, pow_add]
    norm_num
    <;> ring
  calc
    ∫ z, (∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) ^ p
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤
          (p.factorial : ℝ) * 4 ^ p := hmoment'
    _ = (p.factorial : ℝ) * 32 * 4 ^ (p - 2) / 2 := by rw [hpower]; ring

end
end MMNNTrain
