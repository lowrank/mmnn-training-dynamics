import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticSpectralRemainderFamily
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

/-- A uniform quadratic-form bound controls every eigenvalue in any
orthogonal spectral diagonalization.  This elementary bridge lets operator
norm estimates feed the spectral Chernoff half-domain without replacing the
operator norm by the generally much larger trace. -/
theorem HasSourceInitialHiddenQuadraticSpectralDiagonalization.eigenvalue_le_of_quadratic_bound
    {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    {bound : ℝ}
    (hquadratic : ∀ x : InitialAmplitudeEuclideanSpace n,
      sourceInitialHiddenQuadraticMatrixForm Q x ≤ bound * ‖x‖ ^ 2)
    (k : Fin n) : spectral.eigenvalue k ≤ bound := by
  let ek : InitialAmplitudeEuclideanSpace n := EuclideanSpace.basisFun (Fin n) ℝ k
  let x : InitialAmplitudeEuclideanSpace n := spectral.diagonalizer.symm ek
  have hdiag : spectral.diagonalizer x = ek := by
    exact spectral.diagonalizer.apply_symm_apply ek
  have hxnorm : ‖x‖ = 1 := by
    dsimp only [x]
    rw [spectral.diagonalizer.symm.norm_map]
    simp only [ek, EuclideanSpace.basisFun_apply, PiLp.norm_single, norm_one]
  have hform := hquadratic x
  rw [spectral.diagonalizes, hdiag, hxnorm, one_pow, mul_one] at hform
  simpa [ek, EuclideanSpace.basisFun_apply, PiLp.single_apply] using hform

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

/-- On the smaller eighth-domain, the logarithmic determinant estimate keeps
the constant needed by the sharp entry-field argument.  The coefficient
`4 / 7` tends in the correct direction toward the optimal `1 / 2`, whereas
the coarser half-domain estimate above has coefficient one. -/
theorem sqrt_one_sub_inv_le_exp_four_sevenths_of_nonneg_le_eighth {x : ℝ}
    (hx_nonneg : 0 ≤ x) (hx_eighth : x ≤ 1 / 8) :
    (Real.sqrt (1 - x))⁻¹ ≤ Real.exp ((4 / 7 : ℝ) * x) := by
  have hbase_pos : 0 < 1 - x := by linarith
  have hratio : (1 - x)⁻¹ - 1 ≤ (8 / 7 : ℝ) * x := by
    rw [sub_le_iff_le_add]
    rw [show (1 - x)⁻¹ = 1 / (1 - x) by rw [one_div]]
    apply (div_le_iff₀ hbase_pos).2
    nlinarith [mul_nonneg hx_nonneg (show 0 ≤ 1 - 8 * x by linarith)]
  have hlog_raw := Real.log_le_sub_one_of_pos (inv_pos.2 hbase_pos)
  have hlog : -Real.log (1 - x) ≤ (8 / 7 : ℝ) * x := by
    rw [Real.log_inv] at hlog_raw
    exact hlog_raw.trans hratio
  have hinv_exp : (1 - x)⁻¹ ≤ Real.exp ((8 / 7 : ℝ) * x) := by
    apply (Real.log_le_iff_le_exp (inv_pos.2 hbase_pos)).mp
    simpa only [Real.log_inv] using hlog
  apply (sq_le_sq₀ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_nonneg _)).mp
  calc
    ((Real.sqrt (1 - x))⁻¹) ^ 2 = (1 - x)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hbase_pos.le]
    _ ≤ Real.exp ((8 / 7 : ℝ) * x) := hinv_exp
    _ = (Real.exp ((4 / 7 : ℝ) * x)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

/-- Product form of the sharp eighth-domain determinant estimate. -/
theorem prod_sqrt_one_sub_inv_le_exp_four_sevenths_sum_of_nonneg_le_eighth
    {m : ℕ} (x : Fin m → ℝ)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1 / 8) :
    (∏ k, (Real.sqrt (1 - x k))⁻¹) ≤
      Real.exp ((4 / 7 : ℝ) * ∑ k, x k) := by
  calc
    (∏ k, (Real.sqrt (1 - x k))⁻¹) ≤
        ∏ k, Real.exp ((4 / 7 : ℝ) * x k) := by
      apply Finset.prod_le_prod
      · intro k _
        exact inv_nonneg.mpr (Real.sqrt_nonneg _)
      · intro k _
        exact sqrt_one_sub_inv_le_exp_four_sevenths_of_nonneg_le_eighth
          (hx k).1 (hx k).2
    _ = Real.exp ((4 / 7 : ℝ) * ∑ k, x k) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]

/-- The sharp eighth-domain trace bound, with separate spectral-radius and
trace inputs.  For the Gaussian variance `1 / 3`, the trace coefficient is
`4 / 21`; this is strictly below the squared manuscript radius `4 / 9` after
the Chernoff factor `1 / 2` is taken into account. -/
theorem sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_eigenvalueBound_eighth
    {n r : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    (threshold c eigenvalueBound traceBound : ℝ)
    (hc : 0 ≤ c)
    (heigenvalue : ∀ k, spectral.eigenvalue k ≤ eigenvalueBound)
    (heighth : c * eigenvalueBound / 3 ≤ 1 / 8)
    (heigenvalue_sum : (∑ k, spectral.eigenvalue k) ≤ traceBound) :
    sourceInitialHiddenQuadraticSpectralChernoffTail spectral threshold c ≤
      Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * traceBound) := by
  unfold sourceInitialHiddenQuadraticSpectralChernoffTail
  have hdomain : ∀ k, 0 ≤ c * spectral.eigenvalue k * (1 / 3 : ℝ) ∧
      c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 8 := by
    intro k
    constructor
    · exact mul_nonneg (mul_nonneg hc (spectral.eigenvalue_nonneg k)) (by norm_num)
    · calc
        c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤
            c * eigenvalueBound * (1 / 3 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (heigenvalue k) hc) (by norm_num)
        _ = c * eigenvalueBound / 3 := by ring
        _ ≤ 1 / 8 := heighth
  calc
    Real.exp (-(c * threshold / 2)) *
        (∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹) ≤
      Real.exp (-(c * threshold / 2)) *
        Real.exp ((4 / 7 : ℝ) *
          ∑ k, c * spectral.eigenvalue k * (1 / 3 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (prod_sqrt_one_sub_inv_le_exp_four_sevenths_sum_of_nonneg_le_eighth
          (fun k ↦ c * spectral.eigenvalue k * (1 / 3 : ℝ)) hdomain)
        (Real.exp_nonneg _)
    _ = Real.exp (-(c * threshold / 2) +
        (4 / 21 : ℝ) * c * (∑ k, spectral.eigenvalue k)) := by
      rw [← Real.exp_add]
      congr 1
      simp_rw [show ∀ x : ℝ, c * x * (1 / 3 : ℝ) = (c / 3) * x by
        intro x
        ring]
      rw [← Finset.mul_sum]
      ring
    _ ≤ Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * traceBound) := by
      apply Real.exp_le_exp.mpr
      gcongr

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

/-- A separate upper bound for the largest spectral coordinate supplies the
Chernoff half-domain, while the eigenvalue sum controls only the exponential
trace term.  Keeping these two inputs separate is essential for Gaussian
quadratic concentration when the trace stays of constant order but the
operator norm tends to zero. -/
theorem sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_eigenvalueBound
    {n r : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    (threshold c eigenvalueBound traceBound : ℝ)
    (hc : 0 ≤ c)
    (heigenvalue : ∀ k, spectral.eigenvalue k ≤ eigenvalueBound)
    (hhalf : c * eigenvalueBound / 3 ≤ 1 / 2)
    (heigenvalue_sum : (∑ k, spectral.eigenvalue k) ≤ traceBound) :
    sourceInitialHiddenQuadraticSpectralChernoffTail spectral threshold c ≤
      Real.exp (-(c * threshold / 2) + c * traceBound / 3) := by
  apply sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_half_domain
    Q spectral threshold c traceBound hc
  · intro k
    have hk_nonneg : 0 ≤ spectral.eigenvalue k := spectral.eigenvalue_nonneg k
    constructor
    · positivity
    · calc
        c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤
            c * eigenvalueBound * (1 / 3 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (heigenvalue k) hc) (by norm_num)
        _ = c * eigenvalueBound / 3 := by ring
        _ ≤ 1 / 2 := hhalf
  · exact heigenvalue_sum

end

end MMNNTrain
