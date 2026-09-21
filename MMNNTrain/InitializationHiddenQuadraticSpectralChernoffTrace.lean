import MMNNTrain.InitializationHiddenQuadraticSpectralRemainderFamily
import Mathlib.Tactic

/-!
The trace-effective spectral Chernoff bound for the hidden quadratic remainder.

The exact finite-dimensional Gaussian Chernoff expression contains one factor
`(1 - c * lambda_k / 3)^(-1/2)` per spectral coordinate.  Counting those
factors would reintroduce the ambient width.  On the explicit half-domain
`0 <= c * lambda_k / 3 <= 1 / 2`, each factor is at most `exp (c * lambda_k /
3)`.  Their product is consequently controlled by the eigenvalue sum, and by
any supplied trace upper bound for that sum.

This is deterministic numerical bookkeeping only.  In particular, the file
does not assert the missing quadratic majorant, spectral diagonalization, or a
trace estimate for the literal remainder; callers must still provide those.
-/

namespace MMNNTrain

open scoped BigOperators

noncomputable section

/-- The one-coordinate estimate behind the trace-effective Chernoff product.
The half-domain is exactly the range in which the elementary logarithmic
estimate gives the economical constant `exp x`. -/
theorem sqrt_one_sub_inv_le_exp_of_nonneg_le_half {x : ℝ}
    (hx_nonneg : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    (Real.sqrt (1 - x))⁻¹ ≤ Real.exp x := by
  have hbase_pos : 0 < 1 - x := by
    linarith
  have hratio : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add]
    rw [show (1 - x)⁻¹ = 1 / (1 - x) by rw [one_div]]
    apply (div_le_iff₀ hbase_pos).2
    nlinarith [mul_nonneg hx_nonneg (show 0 ≤ 1 - 2 * x by linarith)]
  have hlog_raw := Real.log_le_sub_one_of_pos (inv_pos.2 hbase_pos)
  have hlog : -Real.log (1 - x) ≤ 2 * x := by
    rw [Real.log_inv] at hlog_raw
    exact hlog_raw.trans hratio
  have hinv_exp : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    apply (Real.log_le_iff_le_exp (inv_pos.2 hbase_pos)).mp
    simpa only [Real.log_inv] using hlog
  apply (sq_le_sq₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)).mp
  calc
    ((Real.sqrt (1 - x))⁻¹) ^ 2 = (1 - x)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hbase_pos.le]
    _ ≤ Real.exp (2 * x) := hinv_exp
    _ = (Real.exp x) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

/-- A finite product of half-domain inverse-square-root factors is bounded by
the exponential of the sum of their parameters. -/
theorem prod_sqrt_one_sub_inv_le_exp_sum_of_nonneg_le_half
    {m : ℕ} (x : Fin m → ℝ)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1 / 2) :
    (∏ k, (Real.sqrt (1 - x k))⁻¹) ≤ Real.exp (∑ k, x k) := by
  calc
    (∏ k, (Real.sqrt (1 - x k))⁻¹) ≤ ∏ k, Real.exp (x k) := by
      apply Finset.prod_le_prod
      · intro k _
        exact inv_nonneg.mpr (Real.sqrt_nonneg _)
      · intro k _
        exact sqrt_one_sub_inv_le_exp_of_nonneg_le_half (hx k).1 (hx k).2
    _ = Real.exp (∑ k, x k) := by
      symm
      simpa using Real.exp_sum (Finset.univ : Finset (Fin m)) x

/-- The spectral Chernoff product is controlled by the sum of its eigenvalues,
without an ambient-width factor. -/
theorem spectral_chernoff_product_le_exp_eigenvalue_sum_of_half_domain
    {n : ℕ} (eigenvalue : Fin n → ℝ) (c : ℝ)
    (hdomain : ∀ k, 0 ≤ c * eigenvalue k * (1 / 3 : ℝ) ∧
      c * eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 2) :
    (∏ k, (Real.sqrt (1 - c * eigenvalue k * (1 / 3 : ℝ)))⁻¹) ≤
      Real.exp (c * (∑ k, eigenvalue k) / 3) := by
  calc
    (∏ k, (Real.sqrt (1 - c * eigenvalue k * (1 / 3 : ℝ)))⁻¹) ≤
        Real.exp (∑ k, c * eigenvalue k * (1 / 3 : ℝ)) := by
      exact prod_sqrt_one_sub_inv_le_exp_sum_of_nonneg_le_half
        (fun k ↦ c * eigenvalue k * (1 / 3 : ℝ)) hdomain
    _ = Real.exp (c * (∑ k, eigenvalue k) / 3) := by
      congr 1
      calc
        (∑ k, c * eigenvalue k * (1 / 3 : ℝ)) =
            ∑ k, (c * (1 / 3 : ℝ)) * eigenvalue k := by
              apply Finset.sum_congr rfl
              intro k _
              ring
        _ = (c * (1 / 3 : ℝ)) * ∑ k, eigenvalue k := by
              rw [Finset.mul_sum]
        _ = c * (∑ k, eigenvalue k) / 3 := by
              ring

/-- The existing finite spectral Chernoff charge is controlled by the
eigenvalue sum whenever every spectral coordinate lies in the explicit
half-domain. -/
theorem sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_eigenvalue_sum_of_half_domain
    {n r : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    (threshold c : ℝ)
    (hdomain : ∀ k, 0 ≤ c * spectral.eigenvalue k * (1 / 3 : ℝ) ∧
      c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 2) :
    sourceInitialHiddenQuadraticSpectralChernoffTail spectral threshold c ≤
      Real.exp (-(c * threshold / 2) + c * (∑ k, spectral.eigenvalue k) / 3) := by
  unfold sourceInitialHiddenQuadraticSpectralChernoffTail
  calc
    Real.exp (-(c * threshold / 2)) *
        (∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹) ≤
        Real.exp (-(c * threshold / 2)) *
          Real.exp (c * (∑ k, spectral.eigenvalue k) / 3) := by
      exact mul_le_mul_of_nonneg_left
        (spectral_chernoff_product_le_exp_eigenvalue_sum_of_half_domain
          spectral.eigenvalue c hdomain)
        (Real.exp_nonneg _)
    _ = Real.exp (-(c * threshold / 2) + c * (∑ k, spectral.eigenvalue k) / 3) := by
      rw [← Real.exp_add]

/-- A separately supplied trace bound turns the exact Chernoff charge into a
width-independent trace tail.  The sum-to-trace relation is an explicit input
because the spectral-diagonalization record intentionally does not yet prove
it for the literal quadratic majorant. -/
theorem sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_half_domain
    {n r : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    (threshold c traceBound : ℝ) (hc : 0 ≤ c)
    (hdomain : ∀ k, 0 ≤ c * spectral.eigenvalue k * (1 / 3 : ℝ) ∧
      c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 2)
    (heigenvalue_sum : (∑ k, spectral.eigenvalue k) ≤ traceBound) :
    sourceInitialHiddenQuadraticSpectralChernoffTail spectral threshold c ≤
      Real.exp (-(c * threshold / 2) + c * traceBound / 3) := by
  apply (sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_eigenvalue_sum_of_half_domain
    Q spectral threshold c hdomain).trans
  apply Real.exp_le_exp.mpr
  have hscaled := mul_le_mul_of_nonneg_left heigenvalue_sum hc
  nlinarith

end

end MMNNTrain
