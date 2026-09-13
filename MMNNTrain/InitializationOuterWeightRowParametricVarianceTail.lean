import MMNNTrain.InitializationOuterWeightRowParametricLinearTail

/-!
Monotonicity of the explicit conditional outer-row Gaussian tail under a
strictly positive uniform variance-proxy cap. The zero-proxy case is not
folded into this division argument.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- A positive uniform upper bound for the literal environment-dependent
variance proxy gives the corresponding uniform pointwise conditional Gaussian
tail. Positivity of each proxy is explicit because the proof compares
reciprocal denominators. -/
theorem initializationOuterWeightRowParametricLinearConditionalKernel_absTail_measure_le_of_variance_le
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℝ)
    (ha : Measurable a) {v : ℝ} (hv : 0 < v)
    (hproxyPos : ∀ e, 0 < (outerWeightLinearVarianceProxy r (a e) : ℝ))
    (hproxyLe : ∀ e, (outerWeightLinearVarianceProxy r (a e) : ℝ) ≤ v)
    {ε : ℝ} (hε : 0 ≤ ε)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    (initializationOuterWeightRowParametricLinearConditionalKernel n r k a e).real
      {x | ε ≤ |x|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * v)) := by
  have hdenomLe : 2 * (outerWeightLinearVarianceProxy r (a e) : ℝ) ≤ 2 * v :=
    mul_le_mul_of_nonneg_left (hproxyLe e) (by norm_num)
  have hden : 0 < 2 * (outerWeightLinearVarianceProxy r (a e) : ℝ) :=
    mul_pos (by norm_num) (hproxyPos e)
  have hdiv : ε ^ 2 / (2 * v) ≤
      ε ^ 2 / (2 * (outerWeightLinearVarianceProxy r (a e) : ℝ)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg ε)
    · exact hden
    · exact hdenomLe
  have hexponent : -ε ^ 2 /
      (2 * (outerWeightLinearVarianceProxy r (a e) : ℝ)) ≤
      -ε ^ 2 / (2 * v) := by
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv
  calc
    (initializationOuterWeightRowParametricLinearConditionalKernel n r k a e).real
        {x | ε ≤ |x|} ≤
        2 * Real.exp (-ε ^ 2 /
          (2 * (outerWeightLinearVarianceProxy r (a e) : ℝ))) :=
      initializationOuterWeightRowParametricLinearConditionalKernel_absTail_measure_le
        n r k a ha e hε
    _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * v)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by norm_num)

end

end MMNNTrain
