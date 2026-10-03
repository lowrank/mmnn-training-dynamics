import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveNet
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Scalar calibration for the deterministic analytic curve net

This file isolates the numerical core of the manuscript's analytic-net
lemma.  Stirling's lower bound converts a logarithmic inequality into a
factorial bound.  The prescribed degree
`ceil (10 A log n / log log n)` then supplies both the inverse-polynomial
Taylor remainder and the entropy-scale degree estimate under explicit,
checkable large-width conditions.
-/

namespace MMNNTrain

noncomputable section

/-- The manuscript degree used for the deterministic analytic curve net. -/
def analyticCurveNetTaylorDegree (A n : ℕ) : ℕ :=
  ⌈10 * (A : ℝ) * Real.log n / Real.log (Real.log n)⌉₊

/-- Stirling turns the natural logarithmic lower bound into the corresponding
factorial domination. -/
theorem two_mul_pow_le_factorial_of_log_le
    {q n E : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hlog : Real.log 2 + (E : ℝ) * Real.log n ≤
      (q : ℝ) * (Real.log q - 1)) :
    2 * (n : ℝ) ^ E ≤ (q.factorial : ℝ) := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlogTwoPi : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    linarith [Real.pi_gt_three]
  have hstirling := Stirling.le_log_factorial_stirling hq0
  have hfactorialLog :
      (q : ℝ) * (Real.log q - 1) ≤ Real.log (q.factorial : ℝ) := by
    calc
      (q : ℝ) * (Real.log q - 1) =
          (q : ℝ) * Real.log q - q := by ring
      _ ≤ (q : ℝ) * Real.log q - q + Real.log q / 2 +
          Real.log (2 * Real.pi) / 2 := by
        nlinarith
      _ ≤ Real.log (q.factorial : ℝ) := hstirling
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hfacpos : 0 < (q.factorial : ℝ) := by positivity
  apply (Real.log_le_log_iff (by positivity : 0 < 2 * (n : ℝ) ^ E) hfacpos).mp
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hnpos.ne'), Real.log_pow]
  exact hlog.trans hfactorialLog

/-- Explicit large-width side conditions used below.  They say that the
degree is at least twice the derivative offset and that its Stirling base has
already entered the `log log n / 2` regime. -/
def AnalyticCurveNetCalibrationReady (A N₀ n : ℕ) : Prop :=
  let t := 10 * (A : ℝ) * Real.log n / Real.log (Real.log n)
  let ell := Real.log (Real.log n)
  2 * (N₀ + 1 : ℝ) ≤ t ∧ 0 < ell ∧
    1 + ell / 2 ≤ Real.log (t / 2)

/-- A more elementary explicit threshold implies the calibration predicate:
`log log n ≥ 12`, `(log log n)^2 ≤ log n`, and room for the fixed derivative
offset.  These inequalities are convenient concrete witnesses for the phrase
"sufficiently large `n`" in the manuscript. -/
theorem analyticCurveNetCalibrationReady_of_explicit
    {A N₀ n : ℕ} (hA : 1 ≤ A) (hn : 2 ≤ n)
    (hlarge : 12 ≤ Real.log (Real.log n))
    (hsquare : (Real.log (Real.log n)) ^ 2 ≤ Real.log n)
    (hoffset : (N₀ + 1 : ℝ) ≤ Real.log (Real.log n)) :
    AnalyticCurveNetCalibrationReady A N₀ n := by
  let L : ℝ := Real.log n
  let ell : ℝ := Real.log L
  let t : ℝ := 10 * (A : ℝ) * L / ell
  have hLpos : 0 < L := by
    dsimp only [L]
    exact Real.log_pos (by exact_mod_cast hn)
  have hell : 0 < ell := by dsimp only [ell, L]; linarith
  have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hApos : (0 : ℝ) < A := zero_lt_one.trans_le hAreal
  have hsell : (N₀ + 1 : ℝ) * ell ≤ L := by
    calc
      (N₀ + 1 : ℝ) * ell ≤ ell * ell :=
        mul_le_mul_of_nonneg_right (by simpa only [ell, L] using hoffset) hell.le
      _ = ell ^ 2 := by ring
      _ ≤ L := by simpa only [ell, L] using hsquare
  have hdegree : 2 * (N₀ + 1 : ℝ) ≤ t := by
    rw [le_div_iff₀ hell]
    nlinarith [mul_nonneg hApos.le hLpos.le]
  have hlogell : Real.log ell ≤ ell / 2 - 1 := by
    have hellfour : 0 < ell / 4 := by positivity
    have hlogfour : Real.log (4 : ℝ) ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      norm_num at h
      exact h
    calc
      Real.log ell = Real.log (ell / 4) + Real.log 4 := by
        rw [← Real.log_mul hellfour.ne' (by norm_num : (4 : ℝ) ≠ 0)]
        congr 1
        field_simp
      _ ≤ (ell / 4 - 1) + 3 :=
        add_le_add (Real.log_le_sub_one_of_pos hellfour) hlogfour
      _ ≤ ell / 2 - 1 := by
        dsimp only [ell, L] at hlarge ⊢
        linarith
  have hratio : L / ell ≤ t / 2 := by
    dsimp only [t]
    field_simp [hell.ne']
    nlinarith [mul_pos hApos hLpos]
  have hbase : 1 + ell / 2 ≤ Real.log (t / 2) := by
    calc
      1 + ell / 2 ≤ ell - Real.log ell := by linarith
      _ = Real.log (L / ell) := by
        rw [Real.log_div hLpos.ne' hell.ne']
      _ ≤ Real.log (t / 2) :=
        Real.log_le_log (div_pos hLpos hell) hratio
  simpa only [AnalyticCurveNetCalibrationReady, L, ell, t] using
    And.intro hdegree (And.intro hell hbase)

/-- The degree prescribed in the manuscript makes the relevant shifted
factorial dominate the polynomial needed for all derivatives through `N₀`.
The exponent has two spare powers, exactly matching the Taylor-net proof. -/
theorem analyticCurveNetTaylorDegree_factorial_dominates
    (K M N₀ D n : ℕ) (hn : 2 ≤ n)
    (hready : AnalyticCurveNetCalibrationReady
      (K + M + N₀ + D + 2) N₀ n) :
    2 * (n : ℝ) ^ (K + M + 3) ≤
      ((analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n - N₀ + 1).factorial : ℝ) := by
  let A : ℕ := K + M + N₀ + D + 2
  let t : ℝ := 10 * (A : ℝ) * Real.log n / Real.log (Real.log n)
  let ell : ℝ := Real.log (Real.log n)
  let d : ℕ := analyticCurveNetTaylorDegree A n
  let q : ℕ := d - N₀ + 1
  have hready' : 2 * (N₀ + 1 : ℝ) ≤ t ∧ 0 < ell ∧
      1 + ell / 2 ≤ Real.log (t / 2) := by
    simpa only [AnalyticCurveNetCalibrationReady, A, t, ell] using hready
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) hready'.1
  have htceil : t ≤ (d : ℝ) := by
    exact Nat.le_ceil t
  have hdOffset : N₀ ≤ d := by
    have : (N₀ : ℝ) ≤ (d : ℝ) := by linarith [hready'.1]
    exact_mod_cast this
  have hqpos : 1 ≤ q := by simp only [q]; omega
  have hqLower : t / 2 ≤ (q : ℝ) := by
    simp only [q, Nat.cast_add, Nat.cast_sub hdOffset, Nat.cast_one]
    linarith [hready'.1]
  have hlogq : 1 + ell / 2 ≤ Real.log q := by
    exact hready'.2.2.trans
      (Real.log_le_log (half_pos htpos) hqLower)
  have hqStirling :
      (5 / 2 : ℝ) * (A : ℝ) * Real.log n ≤
        (q : ℝ) * (Real.log q - 1) := by
    have hqnonneg : 0 ≤ (q : ℝ) := by positivity
    have hellnonneg : 0 ≤ ell / 2 := (div_pos hready'.2.1 (by norm_num)).le
    calc
      (5 / 2 : ℝ) * (A : ℝ) * Real.log n = (t / 2) * (ell / 2) := by
        have hellne : Real.log (Real.log n) ≠ 0 := by
          simpa only [ell] using hready'.2.1.ne'
        dsimp only [t, ell]
        field_simp [hellne]
        ring_nf
      _ ≤ (q : ℝ) * (ell / 2) :=
        mul_le_mul_of_nonneg_right hqLower hellnonneg
      _ ≤ (q : ℝ) * (Real.log q - 1) := by
        apply mul_le_mul_of_nonneg_left _ hqnonneg
        linarith
  have hnlog : Real.log 2 ≤ Real.log n := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hcoefficient :
      (1 : ℝ) + (K + M + 3 : ℕ) ≤ (5 / 2 : ℝ) * (A : ℝ) := by
    dsimp only [A]
    push_cast
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hN₀ : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith
  have hlogTarget : Real.log 2 + (K + M + 3 : ℕ) * Real.log n ≤
      (5 / 2 : ℝ) * (A : ℝ) * Real.log n := by
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ n by omega))
    calc
      Real.log 2 + (K + M + 3 : ℕ) * Real.log n ≤
          (1 + (K + M + 3 : ℕ)) * Real.log n := by
            push_cast
            nlinarith
      _ ≤ (5 / 2 : ℝ) * (A : ℝ) * Real.log n := by
        exact mul_le_mul_of_nonneg_right hcoefficient hlogn
  exact two_mul_pow_le_factorial_of_log_le hqpos (by omega)
    (hlogTarget.trans hqStirling)

/-- The preceding factorial estimate gives the exact inverse-polynomial
Taylor remainder scale used in the manuscript. -/
theorem analyticCurveNetTaylorDegree_remainder_le
    (K M N₀ D n : ℕ) (hn : 2 ≤ n)
    (hready : AnalyticCurveNetCalibrationReady
      (K + M + N₀ + D + 2) N₀ n) :
    (2 * (n : ℝ) ^ (K + 1)) /
        ((analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n - N₀ + 1).factorial : ℝ) ≤
      1 / (n : ℝ) ^ (M + 2) := by
  have hfac := analyticCurveNetTaylorDegree_factorial_dominates
    K M N₀ D n hn hready
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hfacpos : 0 <
      ((analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n - N₀ + 1).factorial : ℝ) := by
    positivity
  apply (div_le_iff₀ hfacpos).2
  calc
    2 * (n : ℝ) ^ (K + 1) ≤
        (1 / (n : ℝ) ^ (M + 2)) * (2 * (n : ℝ) ^ (K + M + 3)) := by
      field_simp
      rw [← pow_add]
      apply le_of_eq
      congr 1
      omega
    _ ≤ (1 / (n : ℝ) ^ (M + 2)) *
        ((analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n - N₀ + 1).factorial : ℝ) := by
      gcongr

/-- The same ceiling choice has the entropy-scale degree bound appearing in
the analytic-net covering calculation. -/
theorem analyticCurveNetTaylorDegree_entropy_scale
    (K M N₀ D n : ℕ) (hn : 2 ≤ n)
    (hell : 0 < Real.log (Real.log n)) :
    ((analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n + 1 : ℕ) : ℝ) *
        (K + M + 2 : ℕ) * Real.log n ≤
      40 * (K + M + N₀ + D + 2 : ℕ) ^ 2 *
        (Real.log n) ^ 2 / Real.log (Real.log n) := by
  let A : ℕ := K + M + N₀ + D + 2
  let t : ℝ := 10 * (A : ℝ) * Real.log n / Real.log (Real.log n)
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    positivity
  have hd : (analyticCurveNetTaylorDegree A n : ℝ) ≤ t + 1 :=
    (Nat.ceil_lt_add_one ht0).le
  have hKANat : K + M + 2 ≤ A := by
    dsimp only [A]
    omega
  have hKA : ((K + M + 2 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hKANat
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ n by omega))
  have hell_le : Real.log (Real.log n) ≤ Real.log n :=
    Real.log_le_self hlogn
  have hApos : 0 < (A : ℝ) := by
    dsimp only [A]
    positivity
  have hAone : (1 : ℝ) ≤ A := by
    exact_mod_cast (show 1 ≤ A by dsimp only [A]; omega)
  have hcross : 2 * Real.log n * Real.log (Real.log n) ≤
      2 * Real.log n * Real.log n :=
    mul_le_mul_of_nonneg_left hell_le (mul_nonneg (by norm_num) hlogn)
  have hscale : 12 * (Real.log n) ^ 2 ≤
      40 * (A : ℝ) * (Real.log n) ^ 2 := by
    have hsquare : 0 ≤ (Real.log n) ^ 2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_right (by nlinarith) hsquare
  change (((analyticCurveNetTaylorDegree A n + 1 : ℕ) : ℝ) *
      ((K + M + 2 : ℕ) : ℝ) * Real.log n ≤
    40 * (A : ℝ) ^ 2 * (Real.log n) ^ 2 / Real.log (Real.log n))
  have hd' : ((analyticCurveNetTaylorDegree A n + 1 : ℕ) : ℝ) ≤ t + 2 := by
    push_cast
    linarith
  have hfirst : ((analyticCurveNetTaylorDegree A n + 1 : ℕ) : ℝ) *
      ((K + M + 2 : ℕ) : ℝ) ≤ (t + 2) * (A : ℝ) := by
    exact mul_le_mul hd' hKA (by positivity) (by linarith [ht0])
  calc
    (((analyticCurveNetTaylorDegree A n + 1 : ℕ) : ℝ) *
        ((K + M + 2 : ℕ) : ℝ) * Real.log n) ≤
        (t + 2) * (A : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right hfirst hlogn
    _ ≤ 40 * (A : ℝ) ^ 2 * (Real.log n) ^ 2 /
        Real.log (Real.log n) := by
      rw [le_div_iff₀ hell]
      dsimp only [t]
      field_simp [hell.ne']
      nlinarith [hcross, hscale, sq_nonneg (Real.log n)]

end

end MMNNTrain
