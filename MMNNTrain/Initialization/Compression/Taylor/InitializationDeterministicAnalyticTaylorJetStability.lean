import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCoefficientGrid

/-!
# Stability of deterministic Taylor-jet curves

The coefficient grid becomes a curve net through the elementary fact that a
coefficient perturbation is amplified on `[-1,1]` by at most the finite
geometric weight `sum_{k ≤ d} 2^k`.  Keeping that exact finite sum is both
shorter and more useful than prematurely choosing logarithmic parameters.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- A vector-valued Taylor jet based at the left endpoint `-1`. -/
def analyticTaylorJetCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (coeff : ℕ → E) (x : ℝ) : E :=
  ∑ k ∈ Finset.range (d + 1), (x + 1) ^ k • coeff k

/-- Taylor's polynomial at base point `-1` is literally an
`analyticTaylorJetCurve`. -/
theorem taylorWithinEval_eq_analyticTaylorJetCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (d : ℕ) (s : Set ℝ) (x : ℝ) :
    taylorWithinEval f d s (-1) x =
      analyticTaylorJetCurve d
        (fun k => (k.factorial : ℝ)⁻¹ • iteratedDerivWithin k f s (-1)) x := by
  rw [taylor_within_apply]
  unfold analyticTaylorJetCurve
  apply Finset.sum_congr rfl
  intro k hk
  rw [sub_neg_eq_add]
  module

/-- Coefficientwise perturbations give a uniform curve perturbation with the
exact finite geometric amplification factor. -/
theorem norm_analyticTaylorJetCurve_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (coeff coeff' : ℕ → E) {rho : ℝ}
    (hcoeff : ∀ k ≤ d, ‖coeff k - coeff' k‖ ≤ rho)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖analyticTaylorJetCurve d coeff x - analyticTaylorJetCurve d coeff' x‖ ≤
      (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k) * rho := by
  rw [analyticTaylorJetCurve, analyticTaylorJetCurve, ← Finset.sum_sub_distrib]
  calc
    ‖∑ k ∈ Finset.range (d + 1),
        ((x + 1) ^ k • coeff k - (x + 1) ^ k • coeff' k)‖ ≤
      ∑ k ∈ Finset.range (d + 1),
        ‖(x + 1) ^ k • coeff k - (x + 1) ^ k • coeff' k‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (d + 1),
        |x + 1| ^ k * ‖coeff k - coeff' k‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_pow]
    _ ≤ ∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k * rho := by
      apply Finset.sum_le_sum
      intro k hk
      have hk_le : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hxabs : |x + 1| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      exact mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) hxabs k) (hcoeff k hk_le)
        (norm_nonneg _) (pow_nonneg (by norm_num) k)
    _ = (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k) * rho := by
      rw [Finset.sum_mul]

/-- Combining the analytic Taylor remainder with coefficient-net error gives
the full uniform approximation budget used by the curve net. -/
theorem norm_analyticSineCurve_sub_analyticTaylorJetCurve_le
    {n r : ℕ} (d : ℕ)
    (c : EuclideanSpace ℝ (Fin r)) (a : Fin n → EuclideanSpace ℝ (Fin r))
    (omega beta : Fin n → ℝ) (homega : ∀ j, |omega j| ≤ 1)
    (coeff' : ℕ → EuclideanSpace ℝ (Fin r)) {rho : ℝ}
    (hcoeff : ∀ k ≤ d,
      ‖(k.factorial : ℝ)⁻¹ •
          iteratedDerivWithin k (analyticSineCurve c a omega beta)
            (Icc (-1 : ℝ) 1) (-1) - coeff' k‖ ≤ rho)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖analyticSineCurve c a omega beta x -
        analyticTaylorJetCurve d coeff' x‖ ≤
      (Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a) *
          2 ^ (d + 1) / d.factorial +
        (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k) * rho := by
  let coeff : ℕ → EuclideanSpace ℝ (Fin r) := fun k =>
    (k.factorial : ℝ)⁻¹ •
      iteratedDerivWithin k (analyticSineCurve c a omega beta)
        (Icc (-1 : ℝ) 1) (-1)
  have htaylor := norm_analyticSineCurve_derivative_sub_taylorJet_le
    0 d c a omega beta homega hx
  have hgrid := norm_analyticTaylorJetCurve_sub_le
    d coeff coeff' hcoeff hx
  rw [iteratedDeriv_zero] at htaylor
  rw [taylorWithinEval_eq_analyticTaylorJetCurve] at htaylor
  calc
    ‖analyticSineCurve c a omega beta x - analyticTaylorJetCurve d coeff' x‖ =
        ‖(analyticSineCurve c a omega beta x - analyticTaylorJetCurve d coeff x) +
          (analyticTaylorJetCurve d coeff x - analyticTaylorJetCurve d coeff' x)‖ := by
      congr 1
      module
    _ ≤ ‖analyticSineCurve c a omega beta x - analyticTaylorJetCurve d coeff x‖ +
        ‖analyticTaylorJetCurve d coeff x - analyticTaylorJetCurve d coeff' x‖ :=
      norm_add_le _ _
    _ ≤ _ := add_le_add htaylor hgrid

end

end MMNNTrain
