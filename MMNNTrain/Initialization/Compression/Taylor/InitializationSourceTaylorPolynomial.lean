import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendrePolynomialErrorTransfer
import Mathlib.Analysis.Calculus.Taylor

/-!
Taylor candidates written directly in the affine polynomial coordinate used by
the shifted-Legendre source subspace.  The analytic envelope for the actual
nested-sine columns remains a separate source-specific obligation.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Reparameterize a source function from `[-1, 1]` to `[0, 1]`. -/
def sourceTaylorRescaled (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (2 * t - 1)

/-- The order-`M` Taylor polynomial of a source function, written in the
affine coordinate that `sourcePolynomialTest` evaluates. -/
def sourceTaylorPolynomial (f : ℝ → ℝ) (M : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (M + 1),
    Polynomial.C ((k.factorial : ℝ)⁻¹ *
      iteratedDerivWithin k (sourceTaylorRescaled f) (Icc 0 1) 0) * Polynomial.X ^ k

/-- The source Taylor candidate has the required degree bound. -/
theorem sourceTaylorPolynomial_mem_degreeLE (f : ℝ → ℝ) (M : ℕ) :
    sourceTaylorPolynomial f M ∈ Polynomial.degreeLE ℝ M := by
  rw [Polynomial.mem_degreeLE]
  refine (Polynomial.degree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro k hk
  refine (Polynomial.degree_C_mul_X_pow_le k _).trans ?_
  exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

/-- The affine polynomial candidate evaluates to the standard Taylor
polynomial of the rescaled source function. -/
theorem sourcePolynomialTest_sourceTaylorPolynomial (f : ℝ → ℝ) (M : ℕ) (x : ℝ) :
    sourcePolynomialTest (sourceTaylorPolynomial f M) x =
      taylorWithinEval (sourceTaylorRescaled f) M (Icc 0 1) 0 ((x + 1) / 2) := by
  rw [taylor_within_apply]
  unfold sourcePolynomialTest sourceTaylorPolynomial
  change (Polynomial.evalRingHom ((x + 1) / 2))
    (∑ k ∈ Finset.range (M + 1), _) = _
  rw [map_sum]
  simp
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- A derivative envelope on the rescaled source interval controls the
pointwise Taylor-candidate error on the original source interval. -/
theorem abs_sub_sourcePolynomialTest_sourceTaylorPolynomial_le
    {f : ℝ → ℝ} {M : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hcont : ContDiffOn ℝ (M + 1) (sourceTaylorRescaled f) (Icc 0 1))
    (hderiv : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (M + 1) (sourceTaylorRescaled f) (Icc 0 1) y‖ ≤ C)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |f x - sourcePolynomialTest (sourceTaylorPolynomial f M) x| ≤ C / M.factorial := by
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hx.1, hx.2]
  have hTaylor := taylor_mean_remainder_bound (f := sourceTaylorRescaled f)
    (a := (0 : ℝ)) (b := 1) (n := M) (x := (x + 1) / 2) (by norm_num) hcont ht hderiv
  rw [← sourcePolynomialTest_sourceTaylorPolynomial f M x] at hTaylor
  have hrescaled : sourceTaylorRescaled f ((x + 1) / 2) = f x := by
    unfold sourceTaylorRescaled
    congr 1
    ring
  rw [hrescaled, Real.norm_eq_abs] at hTaylor
  have hpow : ((x + 1) / 2) ^ (M + 1) ≤ 1 :=
    pow_le_one₀ ht.1 ht.2
  calc
    |f x - sourcePolynomialTest (sourceTaylorPolynomial f M) x| ≤
        C * ((x + 1) / 2) ^ (M + 1) / M.factorial := by simpa using hTaylor
    _ ≤ C * 1 / M.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (by positivity)
    _ = C / M.factorial := by ring

/-- A derivative envelope controls the normalized-`L²` error of the direct
source Taylor candidate. -/
theorem norm_sub_sourceTaylorPolynomialTestL2_le
    {f : ℝ → ℝ} {M : ℕ} {C : ℝ} (hf : MemLp f 2 normalizedIntervalMeasure)
    (hC : 0 ≤ C)
    (hcont : ContDiffOn ℝ (M + 1) (sourceTaylorRescaled f) (Icc 0 1))
    (hderiv : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (M + 1) (sourceTaylorRescaled f) (Icc 0 1) y‖ ≤ C) :
    ‖hf.toLp f - sourcePolynomialTestL2 (sourceTaylorPolynomial f M)‖ ≤
      C / M.factorial := by
  apply norm_sub_sourcePolynomialTestL2_le_of_ae_abs_sub_le hf
    (div_nonneg hC (by positivity))
  rw [normalizedIntervalMeasure]
  filter_upwards [Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)] with x hx
  exact abs_sub_sourcePolynomialTest_sourceTaylorPolynomial_le hC hcont hderiv hx

end

end MMNNTrain
