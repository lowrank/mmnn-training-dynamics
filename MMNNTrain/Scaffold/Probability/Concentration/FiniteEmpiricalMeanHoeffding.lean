import Mathlib.Probability.Moments.SubGaussian

/-!
The finite independent-sum concentration bridge used by the empirical
five-mode covariance route.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The sub-Gaussian variance proxy from Hoeffding's lemma on `[a, b]`. -/
def boundedIntervalSubgaussianVariance (a b : ℝ) : ℝ≥0 :=
  (‖b - a‖₊ / 2) ^ 2

/-- A bounded independent family has the usual Hoeffding upper tail after
centering each summand by its integral. -/
theorem measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} (X : ι → Ω → ℝ) (h_indep : iIndepFun X μ) {a b ε : ℝ}
    {s : Finset ι} (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_bound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - μ[X i])} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ _i ∈ s, boundedIntervalSubgaussianVariance a b)) := by
  let Y : ι → Ω → ℝ := fun i ↦ (fun x : ℝ ↦ x - μ[X i]) ∘ X i
  have h_centered : iIndepFun Y μ :=
    h_indep.comp (fun i x ↦ x - μ[X i]) (fun _ ↦ measurable_id.sub measurable_const)
  have h_sub : ∀ i, HasSubgaussianMGF (Y i) (boundedIntervalSubgaussianVariance a b) μ := by
    intro i
    change HasSubgaussianMGF (fun ω ↦ X i ω - μ[X i])
      ((‖b - a‖₊ / 2) ^ 2) μ
    exact hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_bound i)
  simpa only [Y, Function.comp_apply] using
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_centered (s := s)
      (fun i _ ↦ h_sub i) hε

end
end MMNNTrain


/-!
The lower half of the bounded empirical Hoeffding estimate.

Negating the entire independent family gives the exact lower-tail form with
the same variance proxy, ready for two-sided finite covariance estimates.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A bounded independent family has the usual Hoeffding lower tail after
centering each summand by its integral. -/
theorem measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} (X : ι → Ω → ℝ) (h_indep : iIndepFun X μ) {a b ε : ℝ}
    {s : Finset ι} (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_bound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) (hε : 0 ≤ ε) :
    μ.real {ω | (∑ i ∈ s, (X i ω - μ[X i])) ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ _i ∈ s, boundedIntervalSubgaussianVariance a b)) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ -X i ω
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (h_meas i).neg
  have hY_bound : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-b) (-a) := by
    intro i
    filter_upwards [h_bound i] with ω hω
    constructor <;> linarith [hω.1, hω.2]
  have hsum (ω : Ω) :
      ∑ i ∈ s, (Y i ω - μ[Y i]) = -∑ i ∈ s, (X i ω - μ[X i]) := by
    simp only [Y, integral_neg]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hvariance :
      boundedIntervalSubgaussianVariance (-b) (-a) =
        boundedIntervalSubgaussianVariance a b := by
    unfold boundedIntervalSubgaussianVariance
    congr 2
    ring_nf
  calc
    μ.real {ω | (∑ i ∈ s, (X i ω - μ[X i])) ≤ -ε} =
        μ.real {ω | ε ≤ ∑ i ∈ s, (Y i ω - μ[Y i])} := by
          congr 1
          ext ω
          change (∑ i ∈ s, (X i ω - μ[X i])) ≤ -ε ↔
            ε ≤ ∑ i ∈ s, (Y i ω - μ[Y i])
          rw [hsum]
          constructor <;> intro hω <;> linarith
    _ ≤ Real.exp (-ε ^ 2 /
        (2 * ∑ _i ∈ s, boundedIntervalSubgaussianVariance (-b) (-a))) :=
      measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc μ Y hY_indep hY_meas hY_bound hε
    _ = Real.exp (-ε ^ 2 /
        (2 * ∑ _i ∈ s, boundedIntervalSubgaussianVariance a b)) := by
      simp_rw [hvariance]

end

end MMNNTrain
