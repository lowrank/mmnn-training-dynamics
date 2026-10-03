import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveGridBridge

/-!
# Deterministic envelopes for coefficient-grid analytic curves

Every coordinate of a coefficient-grid centre is explicitly bounded.  The
factorial Taylor representation then gives a uniform coordinate envelope and
a Lipschitz modulus on the normalized source interval.  These are precisely
the deterministic inputs used by fixed-curve kernel interpolation.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Every scalar coordinate of a nonnegative-step grid centre lies in the
explicit symmetric box of radius `R + step * L`. -/
theorem abs_analyticCoefficientGridCenter_apply_le
    (q L : ℕ) {R step : ℝ} (hR : 0 ≤ R) (hstep : 0 ≤ step)
    (u : analyticCoefficientGridIndex q L) (p : Fin q) :
    |analyticCoefficientGridCenter q L R step u p| ≤ R + step * L := by
  have huNat : (u p : ℕ) ≤ L := Nat.le_of_lt_succ (u p).isLt
  have hu : (u p : ℝ) ≤ L := by exact_mod_cast huNat
  have hu0 : (0 : ℝ) ≤ u p := by positivity
  change |-R + step * (u p : ℝ)| ≤ R + step * L
  rw [abs_le]
  constructor <;> nlinarith

/-- Each coordinate of every unpacked Taylor block inherits the scalar grid
centre bound. -/
theorem abs_unflattenAnalyticTaylorCoefficientGridCenter_apply_le
    (r d L : ℕ) {R step : ℝ} (hR : 0 ≤ R) (hstep : 0 ≤ step)
    (u : analyticCoefficientGridIndex (r * (d + 1)) L)
    (k : Fin (d + 1)) (i : Fin r) :
    |unflattenAnalyticTaylorCoefficients r d
        (analyticCoefficientGridCenter (r * (d + 1)) L R step u) k i| ≤
      R + step * L := by
  rw [unflattenAnalyticTaylorCoefficients_apply]
  exact abs_analyticCoefficientGridCenter_apply_le _ _ hR hstep _ _

/-- A factorial-weighted envelope for every coordinate of every analytic
coefficient-grid curve on `[-1,1]`. -/
theorem abs_analyticTaylorCoefficientGridCurve_apply_le
    (r d L : ℕ) {R step : ℝ} (hR : 0 ≤ R) (hstep : 0 ≤ step)
    (u : analyticCoefficientGridIndex (r * (d + 1)) L)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (i : Fin r) :
    |analyticTaylorCoefficientGridCurve r d L R step u x i| ≤
      (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
        (R + step * L) := by
  have hxabs : |x + 1| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  unfold analyticTaylorCoefficientGridCurve analyticRawTaylorJetCurve
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  calc
    |∑ k ∈ Finset.range (d + 1),
        ((((k.factorial : ℝ)⁻¹ * (x + 1) ^ k) •
          if hk : k < d + 1 then
            unflattenAnalyticTaylorCoefficients r d
              (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hk⟩
          else 0) i)| ≤
      ∑ k ∈ Finset.range (d + 1),
        |((((k.factorial : ℝ)⁻¹ * (x + 1) ^ k) •
          if hk : k < d + 1 then
            unflattenAnalyticTaylorCoefficients r d
              (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hk⟩
          else 0) i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1),
        ((2 : ℝ) ^ k / k.factorial) * (R + step * L) := by
      apply Finset.sum_le_sum
      intro k hk
      have hklt : k < d + 1 := Finset.mem_range.mp hk
      simp only [hklt, dite_eq_left, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_inv, Nat.abs_cast, abs_pow]
      calc
        (k.factorial : ℝ)⁻¹ * |x + 1| ^ k *
            |unflattenAnalyticTaylorCoefficients r d
              (analyticCoefficientGridCenter (r * (d + 1)) L R step u)
              ⟨k, hklt⟩ i| ≤
          (k.factorial : ℝ)⁻¹ * 2 ^ k * (R + step * L) := by
            gcongr
            exact abs_unflattenAnalyticTaylorCoefficientGridCenter_apply_le
              r d L hR hstep u ⟨k, hklt⟩ i
        _ = ((2 : ℝ) ^ k / k.factorial) * (R + step * L) := by ring
    _ = (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
        (R + step * L) := by rw [Finset.sum_mul]

/-- The differentiated Taylor polynomial gives a source-interval Lipschitz
constant, uniform over every grid centre and output coordinate. -/
theorem abs_analyticTaylorCoefficientGridCurve_sub_le
    (r d L : ℕ) {R step : ℝ} (hR : 0 ≤ R) (hstep : 0 ≤ step)
    (u : analyticCoefficientGridIndex (r * (d + 1)) L)
    {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (i : Fin r) :
    |analyticTaylorCoefficientGridCurve r d L R step u s i -
        analyticTaylorCoefficientGridCurve r d L R step u t i| ≤
      ((∑ k ∈ Finset.range (d + 1),
          (k : ℝ) * (2 : ℝ) ^ (k - 1) / k.factorial) *
        (R + step * L)) * |s - t| := by
  have hsabs : |s + 1| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have htabs : |t + 1| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  unfold analyticTaylorCoefficientGridCurve analyticRawTaylorJetCurve
  rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.range (d + 1),
        (((((k.factorial : ℝ)⁻¹ * (s + 1) ^ k) •
          if hk : k < d + 1 then
            unflattenAnalyticTaylorCoefficients r d
              (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hk⟩
          else 0) i) -
        ((((k.factorial : ℝ)⁻¹ * (t + 1) ^ k) •
          if hk : k < d + 1 then
            unflattenAnalyticTaylorCoefficients r d
              (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hk⟩
          else 0) i))| ≤
      ∑ k ∈ Finset.range (d + 1),
        |(((((k.factorial : ℝ)⁻¹ * (s + 1) ^ k) •
          if hk : k < d + 1 then
            unflattenAnalyticTaylorCoefficients r d
              (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hk⟩
          else 0) i) -
        ((((k.factorial : ℝ)⁻¹ * (t + 1) ^ k) •
          if hk : k < d + 1 then
            unflattenAnalyticTaylorCoefficients r d
              (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hk⟩
          else 0) i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1),
        (((k : ℝ) * (2 : ℝ) ^ (k - 1) / k.factorial) *
          (R + step * L)) * |s - t| := by
      apply Finset.sum_le_sum
      intro k hk
      have hklt : k < d + 1 := Finset.mem_range.mp hk
      simp only [hklt, dite_eq_left, PiLp.smul_apply, smul_eq_mul]
      rw [← sub_mul, abs_mul]
      have hpow := abs_pow_sub_pow_le (s + 1) (t + 1) k
      have hmax : max |s + 1| |t + 1| ≤ 2 := max_le hsabs htabs
      calc
        |(k.factorial : ℝ)⁻¹ * (s + 1) ^ k -
            (k.factorial : ℝ)⁻¹ * (t + 1) ^ k| *
            |unflattenAnalyticTaylorCoefficients r d
              (analyticCoefficientGridCenter (r * (d + 1)) L R step u)
              ⟨k, hklt⟩ i| =
          (k.factorial : ℝ)⁻¹ * |(s + 1) ^ k - (t + 1) ^ k| *
            |unflattenAnalyticTaylorCoefficients r d
              (analyticCoefficientGridCenter (r * (d + 1)) L R step u)
              ⟨k, hklt⟩ i| := by
                rw [← mul_sub, abs_mul, abs_inv, Nat.abs_cast]
        _ ≤ (k.factorial : ℝ)⁻¹ *
            (|s - t| * (k : ℝ) * 2 ^ (k - 1)) * (R + step * L) := by
              gcongr
              · simpa only [add_sub_add_right_eq_sub] using hpow.trans
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) hmax (k - 1))
                    (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg k)))
              · exact abs_unflattenAnalyticTaylorCoefficientGridCenter_apply_le
                  r d L hR hstep u ⟨k, hklt⟩ i
        _ = (((k : ℝ) * 2 ^ (k - 1) / k.factorial) *
            (R + step * L)) * |s - t| := by ring
    _ = ((∑ k ∈ Finset.range (d + 1),
          (k : ℝ) * (2 : ℝ) ^ (k - 1) / k.factorial) *
        (R + step * L)) * |s - t| := by
      rw [Finset.sum_mul, Finset.sum_mul]

end

end MMNNTrain
