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
