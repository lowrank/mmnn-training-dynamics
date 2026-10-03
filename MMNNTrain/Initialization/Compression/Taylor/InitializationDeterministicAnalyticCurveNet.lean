import MMNNTrain.Initialization.Fields.Uniform.InitializationAffineSineTaylor
import Mathlib.Analysis.Calculus.Taylor

/-!
# Deterministic Taylor jets for the analytic hidden-curve class

This is the quantitative approximation core of the manuscript's deterministic
analytic curve net.  A curve is written by columns as
`c + ∑ j, sin (ω j * x + β j) • a j`.  Unit inner frequencies make every
positive derivative at most `√n` times the Frobenius norm of the columns.
Taylor's theorem then gives one explicit factorial remainder simultaneously
for every prescribed derivative order.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The literal vector-valued curve `c + a Φ` written in terms of the columns of `a`. -/
def analyticSineCurve {n r : ℕ} (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r)) (ω β : Fin n → ℝ) (x : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  c + ∑ j, affineSine (ω j) (β j) x • a j

/-- The Euclidean/Frobenius norm of the matrix represented by its columns. -/
def analyticSineColumnFrobeniusNorm {n r : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin r)) : ℝ :=
  Real.sqrt (∑ j, ‖a j‖ ^ 2)

/-- The source paper's analytic class has a uniform pointwise hidden-site
bound. This version isolates the reusable deterministic inequality before
the manuscript's polynomial coefficient budget is substituted. -/
theorem norm_analyticSineCurve_le_center_add_sqrt_card_mul_frobenius
    {n r : ℕ} (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r)) (ω β : Fin n → ℝ) (x : ℝ) :
    ‖analyticSineCurve c a ω β x‖ ≤
      ‖c‖ + Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a := by
  unfold analyticSineCurve
  calc
    ‖c + ∑ j, affineSine (ω j) (β j) x • a j‖ ≤
        ‖c‖ + ‖∑ j, affineSine (ω j) (β j) x • a j‖ := norm_add_le _ _
    _ ≤ ‖c‖ + ∑ j, ‖affineSine (ω j) (β j) x • a j‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ ‖c‖ + ∑ j, ‖a j‖ := by
      gcongr
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right
        (show |affineSine (ω j) (β j) x| ≤ 1 by
          unfold affineSine
          exact Real.abs_sin_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ ‖c‖ + Real.sqrt (n : ℝ) * Real.sqrt (∑ j, ‖a j‖ ^ 2) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖a j‖)
      gcongr
      simpa using hcs
    _ = ‖c‖ + Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a := rfl

/-- The manuscript analytic class with exponent four has pointwise hidden
sites inside the polynomial ball used for the initialized-field net. -/
theorem norm_analyticSineCurve_le_pow_five_of_budget
    {n r : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r)) (ω β : Fin n → ℝ)
    (hbudget : ‖c‖ + analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4)
    (x : ℝ) :
    ‖analyticSineCurve c a ω β x‖ ≤ (n : ℝ) ^ 5 := by
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hnreal)
  have hF : 0 ≤ analyticSineColumnFrobeniusNorm a := Real.sqrt_nonneg _
  have hc : 0 ≤ ‖c‖ := norm_nonneg _
  calc
    ‖analyticSineCurve c a ω β x‖ ≤
        ‖c‖ + Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a :=
      norm_analyticSineCurve_le_center_add_sqrt_card_mul_frobenius c a ω β x
    _ ≤ ‖c‖ + (n : ℝ) * analyticSineColumnFrobeniusNorm a := by
      have h := mul_le_mul_of_nonneg_right hsqrt hF
      linarith
    _ ≤ (n : ℝ) * (‖c‖ + analyticSineColumnFrobeniusNorm a) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnreal) hc]
    _ ≤ (n : ℝ) * (n : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = (n : ℝ) ^ 5 := by ring

#print axioms norm_analyticSineCurve_le_center_add_sqrt_card_mul_frobenius
#print axioms norm_analyticSineCurve_le_pow_five_of_budget

/-- Literal analytic hidden curves are smooth to every finite order. -/
theorem contDiff_analyticSineCurve {n r : ℕ} (m : ℕ)
    (c : EuclideanSpace ℝ (Fin r)) (a : Fin n → EuclideanSpace ℝ (Fin r))
    (ω β : Fin n → ℝ) :
    ContDiff ℝ m (analyticSineCurve c a ω β) := by
  unfold analyticSineCurve
  unfold affineSine
  fun_prop

/-- Exact positive-order derivative formula for the literal analytic curve. -/
theorem iteratedDeriv_analyticSineCurve {n r : ℕ} (m : ℕ) (hm : 0 < m)
    (c : EuclideanSpace ℝ (Fin r)) (a : Fin n → EuclideanSpace ℝ (Fin r))
    (ω β : Fin n → ℝ) (x : ℝ) :
    iteratedDeriv m (analyticSineCurve c a ω β) x =
      ∑ j, (ω j ^ m * iteratedDeriv m Real.sin (ω j * x + β j)) • a j := by
  unfold analyticSineCurve
  rw [iteratedDeriv_const_add hm]
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDeriv_smul_const]
    · rw [iteratedDeriv_affineSine]
    · unfold affineSine
      fun_prop
  · intro j _
    unfold affineSine
    fun_prop

/-- Unit frequencies give the manuscript's all-order `√n` Frobenius envelope. -/
theorem norm_iteratedDeriv_analyticSineCurve_le_sqrt_card_mul_frobenius
    {n r : ℕ} (m : ℕ) (hm : 0 < m)
    (c : EuclideanSpace ℝ (Fin r)) (a : Fin n → EuclideanSpace ℝ (Fin r))
    (ω β : Fin n → ℝ) (hω : ∀ j, |ω j| ≤ 1) (x : ℝ) :
    ‖iteratedDeriv m (analyticSineCurve c a ω β) x‖ ≤
      Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a := by
  rw [iteratedDeriv_analyticSineCurve m hm]
  calc
    ‖∑ j, (ω j ^ m * iteratedDeriv m Real.sin (ω j * x + β j)) • a j‖ ≤
        ∑ j, ‖(ω j ^ m * iteratedDeriv m Real.sin (ω j * x + β j)) • a j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, ‖a j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
      have hpow : |ω j| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (hω j)
      have hsin : |iteratedDeriv m Real.sin (ω j * x + β j)| ≤ 1 :=
        Real.abs_iteratedDeriv_sin_le_one m _
      have hcoef : |ω j| ^ m * |iteratedDeriv m Real.sin (ω j * x + β j)| ≤ 1 := by
        calc
          _ ≤ 1 * 1 := mul_le_mul hpow hsin
            (abs_nonneg _) (by positivity)
          _ = 1 := one_mul 1
      exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (∑ j, ‖a j‖ ^ 2) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖a j‖)
      simpa using hcs
    _ = Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a := rfl

/-- Iterating derivatives adds their orders.  This small algebraic bridge is
useful when Taylor's theorem is applied to a derivative of a curve. -/
theorem iteratedDeriv_iteratedDeriv_eq_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p q : ℕ) (f : ℝ → E) :
    iteratedDeriv q (iteratedDeriv p f) = iteratedDeriv (p + q) f := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ]
      congr 1

/-- Quantitative Taylor approximation of every positive-order jet.  The base
point `-1` avoids a sign split while retaining the manuscript's factorial
decay; the harmless `2^(d+1)` is the diameter of `[-1,1]`. -/
theorem norm_analyticSineCurve_derivative_sub_taylorJet_le
    {n r : ℕ} (m d : ℕ)
    (c : EuclideanSpace ℝ (Fin r)) (a : Fin n → EuclideanSpace ℝ (Fin r))
    (ω β : Fin n → ℝ) (hω : ∀ j, |ω j| ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv m (analyticSineCurve c a ω β) x -
        taylorWithinEval (iteratedDeriv m (analyticSineCurve c a ω β)) d
          (Icc (-1 : ℝ) 1) (-1) x‖ ≤
      (Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a) *
        2 ^ (d + 1) / d.factorial := by
  let f := analyticSineCurve c a ω β
  have hf : ContDiff ℝ (m + d + 1) f :=
    contDiff_analyticSineCurve (m + d + 1) c a ω β
  have hjetGlobal : ContDiff ℝ (d + 1) (iteratedDeriv m f) := by
    apply (contDiff_nat_iff_iteratedDeriv (n := d + 1)).2
    constructor
    · intro q hq
      rw [iteratedDeriv_iteratedDeriv_eq_add]
      exact hf.continuous_iteratedDeriv (m + q) (by
        exact_mod_cast Nat.add_le_add_left hq m)
    · intro q hq
      rw [iteratedDeriv_iteratedDeriv_eq_add]
      exact hf.differentiable_iteratedDeriv (m + q) (by
        exact_mod_cast Nat.add_lt_add_left hq m)
  have hjet : ContDiffOn ℝ (d + 1) (iteratedDeriv m f) (Icc (-1 : ℝ) 1) :=
    hjetGlobal.contDiffOn
  have hderiv : ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDerivWithin (d + 1) (iteratedDeriv m f) (Icc (-1 : ℝ) 1) y‖ ≤
        Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      hjetGlobal.contDiffAt hy, iteratedDeriv_iteratedDeriv_eq_add]
    exact norm_iteratedDeriv_analyticSineCurve_le_sqrt_card_mul_frobenius
      (m + (d + 1)) (by omega) c a ω β hω y
  have ht := taylor_mean_remainder_bound (f := iteratedDeriv m f)
    (a := (-1 : ℝ)) (b := 1) (C := Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a)
    (x := x) (n := d) (by norm_num) hjet hx hderiv
  have hxpow : (x - (-1 : ℝ)) ^ (d + 1) ≤ 2 ^ (d + 1) := by
    exact pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
  have hC : 0 ≤ Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a := by
    unfold analyticSineColumnFrobeniusNorm
    positivity
  exact ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxpow hC) (by positivity))

/-- One degree gives a simultaneous deterministic approximation of every jet
up to `N₀`.  In particular, order zero approximates the curve itself; the
constant vector `c` disappears from the remainder because `d + 1 > 0`. -/
theorem analyticSineCurve_finiteJet_taylor_approximation
    {n r : ℕ} (N₀ d : ℕ)
    (c : EuclideanSpace ℝ (Fin r)) (a : Fin n → EuclideanSpace ℝ (Fin r))
    (ω β : Fin n → ℝ) (hω : ∀ j, |ω j| ≤ 1) :
    ∀ m ≤ N₀, ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv m (analyticSineCurve c a ω β) x -
          taylorWithinEval (iteratedDeriv m (analyticSineCurve c a ω β)) d
            (Icc (-1 : ℝ) 1) (-1) x‖ ≤
        (Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a) *
          2 ^ (d + 1) / d.factorial := by
  intro m _ x hx
  exact norm_analyticSineCurve_derivative_sub_taylorJet_le m d c a ω β hω hx

end

end MMNNTrain
