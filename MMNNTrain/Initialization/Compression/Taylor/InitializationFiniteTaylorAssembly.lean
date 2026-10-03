import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendrePolynomialL2Span

/-!
Finite linear-combination assembly for the direct Taylor source-compression
route.  This keeps all amplitude factors explicit and turns columnwise `L²`
Taylor errors into a single field-coordinate error without any Sobolev API.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem sourcePolynomialTestL2_finset_sum_smul {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (p : ι → Polynomial ℝ) :
    sourcePolynomialTestL2 (∑ i ∈ s, a i • p i) =
      ∑ i ∈ s, a i • sourcePolynomialTestL2 (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sourcePolynomialTestL2_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, sourcePolynomialTestL2_add,
      sourcePolynomialTestL2_smul, ih]

/-- A finite linear combination of `L²` column approximations has error at
most the amplitude-weighted sum of their individual errors. -/
theorem norm_sub_sum_smul_sourcePolynomialTestL2_le {ι : Type*} [Fintype ι]
    (F : ι → Lp ℝ 2 normalizedIntervalMeasure) (a : ι → ℝ)
    (p : ι → Polynomial ℝ) (C : ι → ℝ)
    (herr : ∀ i, ‖F i - sourcePolynomialTestL2 (p i)‖ ≤ C i) :
    ‖∑ i, a i • F i - sourcePolynomialTestL2 (∑ i, a i • p i)‖ ≤
      ∑ i, |a i| * C i := by
  classical
  rw [show (∑ i, a i • p i) = ∑ i ∈ (Finset.univ : Finset ι), a i • p i by
    simp, sourcePolynomialTestL2_finset_sum_smul]
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i, (a i • F i - a i • sourcePolynomialTestL2 (p i))‖ ≤
        ∑ i, ‖a i • F i - a i • sourcePolynomialTestL2 (p i)‖ :=
      norm_sum_le _ _
    _ = ∑ i, ‖a i‖ * ‖F i - sourcePolynomialTestL2 (p i)‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← smul_sub, norm_smul]
    _ ≤ ∑ i, ‖a i‖ * C i := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (herr i) (norm_nonneg _)
    _ = ∑ i, |a i| * C i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs]

end

end MMNNTrain
