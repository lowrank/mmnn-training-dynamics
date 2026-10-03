import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceTaylorPolynomial

/-!
The explicit Taylor envelope for one affine sine.  These are the inner
features of the initialized MMNN; the nonlinear outer composition remains a
separate analytic-envelope problem.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A sine with affine phase. -/
def affineSine (ω β : ℝ) (x : ℝ) : ℝ :=
  Real.sin (ω * x + β)

/-- Rescaling the source interval turns an affine sine into another affine
sine with doubled frequency. -/
theorem sourceTaylorRescaled_affineSine (ω β : ℝ) :
    sourceTaylorRescaled (affineSine ω β) = affineSine (2 * ω) (β - ω) := by
  funext t
  unfold sourceTaylorRescaled affineSine
  congr 1
  ring

/-- Iterated derivatives of an affine sine have the expected frequency
factor. -/
theorem iteratedDeriv_affineSine (m : ℕ) (ω β x : ℝ) :
    iteratedDeriv m (affineSine ω β) x =
      ω ^ m * iteratedDeriv m Real.sin (ω * x + β) := by
  have hshift : ContDiff ℝ m (fun u : ℝ => Real.sin (u + β)) := by fun_prop
  change iteratedDeriv m (fun t : ℝ => (fun u : ℝ => Real.sin (u + β)) (ω * t)) x = _
  rw [iteratedDeriv_comp_const_mul hshift ω, iteratedDeriv_comp_add_const]

/-- The rescaled affine sine has the exact uniform iterated-derivative
envelope used by the Taylor remainder. -/
theorem norm_iteratedDerivWithin_sourceTaylorRescaled_affineSine_le
    (m : ℕ) (ω β y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin m (sourceTaylorRescaled (affineSine ω β)) (Icc 0 1) y‖ ≤
      |2 * ω| ^ m := by
  rw [sourceTaylorRescaled_affineSine]
  have hglobal : ContDiff ℝ m (affineSine (2 * ω) (β - ω)) := by
    unfold affineSine
    fun_prop
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    hglobal.contDiffAt hy, Real.norm_eq_abs, iteratedDeriv_affineSine]
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
    (Real.abs_iteratedDeriv_sin_le_one m _)

/-- An affine sine belongs to normalized source `L²`. -/
theorem affineSine_memLpTwo (ω β : ℝ) :
    MemLp (affineSine ω β) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq (by
    unfold affineSine
    fun_prop)]
  rw [normalizedIntervalMeasure]
  exact ((by
    unfold affineSine
    fun_prop : Continuous (affineSine ω β)).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The direct source Taylor candidate for an affine sine has its factorial
normalized-`L²` remainder bound. -/
theorem norm_sub_affineSine_sourceTaylorPolynomialTestL2_le (ω β : ℝ) (M : ℕ) :
    ‖(affineSine_memLpTwo ω β).toLp (affineSine ω β) -
        sourcePolynomialTestL2 (sourceTaylorPolynomial (affineSine ω β) M)‖ ≤
      |2 * ω| ^ (M + 1) / M.factorial := by
  apply norm_sub_sourceTaylorPolynomialTestL2_le (affineSine_memLpTwo ω β)
    (pow_nonneg (abs_nonneg _) _)
  · rw [sourceTaylorRescaled_affineSine]
    unfold affineSine
    fun_prop
  · intro y hy
    exact norm_iteratedDerivWithin_sourceTaylorRescaled_affineSine_le (M + 1) ω β y hy

end

end MMNNTrain
