import Mathlib.Probability.Independence.Integration

/-!
# Second moments of independent Hilbert-valued sample means

This module records the elementary orthogonality calculation for a finite
sum of independent, centered Hilbert-valued random variables.  Integrability
of the squared norms is stated explicitly: Bochner integrability alone does
not imply existence of a second moment.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

variable {Ω E ι : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_inner_independentFamily
    {μ : Measure Ω} {X : ι → Ω → E} (hX : ∀ i, Integrable (X i) μ)
    (hXsq : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ)
    (hIndep : iIndepFun X μ) (i j : ι) :
    Integrable (fun ω ↦ inner ℝ (X i ω) (X j ω)) μ := by
  by_cases hij : i = j
  · subst j
    simpa only [real_inner_self_eq_norm_sq] using hXsq i
  · exact (hIndep.indepFun hij).integrable_bilin (hX i) (hX j) (innerSL ℝ)

/-- The squared norm of a finite sum of independent centered Hilbert-valued
random variables is integrable. -/
theorem integrable_norm_sq_finsetSum_of_independent
    {μ : Measure Ω} {X : ι → Ω → E} (s : Finset ι)
    (hX : ∀ i, Integrable (X i) μ)
    (hXsq : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ)
    (hIndep : iIndepFun X μ) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, X i ω‖ ^ 2) μ := by
  have hinner (i j : ι) :
      Integrable (fun ω ↦ inner ℝ (X i ω) (X j ω)) μ :=
    integrable_inner_independentFamily hX hXsq hIndep i j
  have hdouble : Integrable (fun ω ↦ ∑ i ∈ s, ∑ j ∈ s,
      inner ℝ (X i ω) (X j ω)) μ := by
    apply integrable_finsetSum
    intro i hi
    apply integrable_finsetSum
    intro j hj
    exact hinner i j
  convert hdouble using 1
  funext ω
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum]

/-- For a finite independent centered family, the second moment of the sum
is exactly the sum of the individual second moments. -/
theorem integral_norm_sq_finsetSum_eq_sum
    [CompleteSpace E] {μ : Measure Ω} {X : ι → Ω → E} (s : Finset ι)
    (hX : ∀ i, Integrable (X i) μ)
    (hXsq : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ)
    (hIndep : iIndepFun X μ)
    (hcenter : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ =
      ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  have hinner (i j : ι) :
      Integrable (fun ω ↦ inner ℝ (X i ω) (X j ω)) μ :=
    integrable_inner_independentFamily hX hXsq hIndep i j
  calc
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ =
        ∫ ω, ∑ i ∈ s, ∑ j ∈ s, inner ℝ (X i ω) (X j ω) ∂μ := by
      congr 1
      funext ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      apply Finset.sum_congr rfl
      intro i hi
      rw [inner_sum]
    _ = ∑ i ∈ s, ∑ j ∈ s, ∫ ω, inner ℝ (X i ω) (X j ω) ∂μ := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum]
        intro j hj
        exact hinner i j
      · intro i hi
        exact integrable_finsetSum s fun j hj ↦ hinner i j
    _ = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        ∑ j ∈ s, ∫ ω, inner ℝ (X i ω) (X j ω) ∂μ =
            ∫ ω, inner ℝ (X i ω) (X i ω) ∂μ := by
          rw [Finset.sum_eq_single i]
          · intro j hj hji
            have hcross :=
              (hIndep.indepFun hji.symm).integral_bilin (hX i) (hX j) (innerSL ℝ)
            change (∫ ω, (innerSL ℝ) (X i ω) (X j ω) ∂μ) = 0
            simpa only [hcenter i, hcenter j, map_zero] using hcross
          · exact fun hnot ↦ (hnot hi).elim
        _ = ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
          congr 1
          funext ω
          exact real_inner_self_eq_norm_sq (X i ω)

/-- Markov bound for an arbitrarily scaled finite independent centered sum.
The result is stated with `measureReal`, matching a real second moment. -/
theorem measureReal_norm_smul_finsetSum_ge_le
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → E} (s : Finset ι)
    (hX : ∀ i, Integrable (X i) μ)
    (hXsq : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ)
    (hIndep : iIndepFun X μ)
    (hcenter : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ‖c • ∑ i ∈ s, X i ω‖} ≤
      c ^ 2 * (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) / ε ^ 2 := by
  let S : Ω → E := fun ω ↦ ∑ i ∈ s, X i ω
  have hSsq : Integrable (fun ω ↦ ‖S ω‖ ^ 2) μ :=
    integrable_norm_sq_finsetSum_of_independent s hX hXsq hIndep
  have hcSsq : Integrable (fun ω ↦ ‖c • S ω‖ ^ 2) μ := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow] using
      hSsq.const_mul (|c| ^ 2)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω ↦ ‖c • S ω‖ ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ sq_nonneg ‖c • S ω‖) hcSsq (ε ^ 2)
  have hset : {ω | ε ^ 2 ≤ ‖c • S ω‖ ^ 2} = {ω | ε ≤ ‖c • S ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact sq_le_sq₀ hε.le (norm_nonneg _)
  rw [hset] at hmarkov
  have hintegral :
      ∫ ω, ‖c • S ω‖ ^ 2 ∂μ =
        c ^ 2 * (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) := by
    calc
      ∫ ω, ‖c • S ω‖ ^ 2 ∂μ =
          c ^ 2 * ∫ ω, ‖S ω‖ ^ 2 ∂μ := by
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, ← integral_const_mul,
          sq_abs]
      _ = _ := by
        rw [integral_norm_sq_finsetSum_eq_sum s hX hXsq hIndep hcenter]
  rw [hintegral] at hmarkov
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  simpa only [S, mul_comm] using hmarkov

/-- Markov bound for the width-normalized empirical average.  The inverse
cardinality is left literal, so this statement also handles the empty sum. -/
theorem measureReal_norm_finsetAverage_ge_le
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → E} (s : Finset ι)
    (hX : ∀ i, Integrable (X i) μ)
    (hXsq : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ)
    (hIndep : iIndepFun X μ)
    (hcenter : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ‖((s.card : ℝ)⁻¹) • ∑ i ∈ s, X i ω‖} ≤
      ((s.card : ℝ)⁻¹) ^ 2 *
        (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) / ε ^ 2 :=
  measureReal_norm_smul_finsetSum_ge_le s hX hXsq hIndep hcenter
    ((s.card : ℝ)⁻¹) hε

end

end MMNNTrain
