import MMNNTrain.Initialization.Fields.Uniform.InitializationAffineSineTaylor

/-!
Taylor envelopes for finite weighted sums of affine sines.  This is the
deterministic analytic input to an initialized hidden coordinate.  The outer
sine composition is deliberately left to the subsequent Faà di Bruno step.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A finite weighted sum of affine sine features. -/
def affineSineSum {n : ℕ} (a ω β : Fin n → ℝ) : ℝ → ℝ :=
  fun x => ∑ j, a j * affineSine (ω j) (β j) x

/-- Weighted affine-sine sums are continuous. -/
theorem continuous_affineSineSum {n : ℕ} (a ω β : Fin n → ℝ) :
    Continuous (affineSineSum a ω β) := by
  unfold affineSineSum affineSine
  fun_prop

/-- The source rescaling doubles every frequency in a weighted affine-sine
sum. -/
theorem sourceTaylorRescaled_affineSineSum {n : ℕ} (a ω β : Fin n → ℝ) :
    sourceTaylorRescaled (affineSineSum a ω β) =
      affineSineSum a (fun j => 2 * ω j) (fun j => β j - ω j) := by
  funext x
  unfold sourceTaylorRescaled affineSineSum affineSine
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring_nf

/-- The iterated derivative of a weighted affine-sine sum is bounded by the
weighted sum of the scalar affine-sine derivative envelopes. -/
theorem norm_iteratedDerivWithin_affineSineSum_le {n : ℕ}
    (m : ℕ) (a ω β : Fin n → ℝ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin m (affineSineSum a ω β) (Icc 0 1) y‖ ≤
      ∑ j, |a j| * |ω j| ^ m := by
  have hcont : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ContDiffWithinAt ℝ m (fun z => a j * affineSine (ω j) (β j) z) (Icc 0 1) y := by
    intro j _
    have hglobal : ContDiff ℝ m (affineSine (ω j) (β j)) := by
      unfold affineSine
      fun_prop
    simpa using (contDiffWithinAt_const (c := a j)).mul hglobal.contDiffWithinAt
  unfold affineSineSum
  rw [iteratedDerivWithin_fun_sum hy (uniqueDiffOn_Icc (by norm_num)) hcont]
  calc
    ‖∑ j, iteratedDerivWithin m (fun z => a j * affineSine (ω j) (β j) z) (Icc 0 1) y‖ ≤
        ∑ j, ‖iteratedDerivWithin m (fun z => a j * affineSine (ω j) (β j) z) (Icc 0 1) y‖ :=
      norm_sum_le _ _
    _ = ∑ j, |a j| * ‖iteratedDerivWithin m (affineSine (ω j) (β j)) (Icc 0 1) y‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [iteratedDerivWithin_const_mul_field]
      simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ ∑ j, |a j| * |ω j| ^ m := by
      apply Finset.sum_le_sum
      intro j _
      have hglobal : ContDiff ℝ m (affineSine (ω j) (β j)) := by
        unfold affineSine
        fun_prop
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        hglobal.contDiffAt hy, Real.norm_eq_abs, iteratedDeriv_affineSine, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
          (Real.abs_iteratedDeriv_sin_le_one m _))
        (abs_nonneg _)

/-- After rescaling the source interval, the derivative envelope gains the
expected factor of two in every frequency. -/
theorem norm_iteratedDerivWithin_sourceTaylorRescaled_affineSineSum_le {n : ℕ}
    (m : ℕ) (a ω β : Fin n → ℝ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin m (sourceTaylorRescaled (affineSineSum a ω β)) (Icc 0 1) y‖ ≤
      ∑ j, |a j| * |2 * ω j| ^ m := by
  rw [sourceTaylorRescaled_affineSineSum]
  exact norm_iteratedDerivWithin_affineSineSum_le m a (fun j => 2 * ω j)
    (fun j => β j - ω j) y hy

/-- A weighted affine-sine sum belongs to normalized source `L²`. -/
theorem affineSineSum_memLpTwo {n : ℕ} (a ω β : Fin n → ℝ) :
    MemLp (affineSineSum a ω β) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq (continuous_affineSineSum a ω β).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_affineSineSum a ω β).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The direct source Taylor candidate for a weighted affine-sine sum has a
factorial normalized-`L²` remainder bound. -/
theorem norm_sub_affineSineSum_sourceTaylorPolynomialTestL2_le {n : ℕ}
    (a ω β : Fin n → ℝ) (M : ℕ) :
    ‖(affineSineSum_memLpTwo a ω β).toLp (affineSineSum a ω β) -
        sourcePolynomialTestL2 (sourceTaylorPolynomial (affineSineSum a ω β) M)‖ ≤
      (∑ j, |a j| * |2 * ω j| ^ (M + 1)) / M.factorial := by
  apply norm_sub_sourceTaylorPolynomialTestL2_le (affineSineSum_memLpTwo a ω β)
    (Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
    (C := ∑ j, |a j| * |2 * ω j| ^ (M + 1))
  · rw [sourceTaylorRescaled_affineSineSum]
    unfold affineSineSum affineSine
    fun_prop
  · intro y hy
    exact norm_iteratedDerivWithin_sourceTaylorRescaled_affineSineSum_le (M + 1) a ω β y hy

end

end MMNNTrain
