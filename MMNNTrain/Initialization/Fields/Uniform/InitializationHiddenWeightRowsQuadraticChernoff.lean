import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenWeightRowsQuadraticLaplace
import Mathlib.Probability.Moments.Basic

/-!
Chernoff lower tails for deterministic weighted initialized hidden-row energy.

The theorem uses the exact independent-row Gaussian Laplace product already
proved for the raw initialization law.  It is a fixed-coefficient statement:
it does not assert a source-uniform chord bound or a covariance tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A deterministic weighted sum of initialized hidden-row squares has the
exact one-parameter Chernoff lower-tail bound from its Gaussian Laplace
product. -/
theorem initialization_hiddenWeight_rows_weighted_sq_measureReal_le_chernoff
    (n r : ℕ) (a : Fin n → ℝ) (threshold c : ℝ) (hc : 0 ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        ∏ _ : Fin r, (Real.sqrt (1 + c * (Real.toNNReal ((trainableVariance n : ℝ) *
          ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμprob
  let energy : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2
  let s : ℝ := -(c / 2)
  have hcoordinate_meas (i : Fin r) : Measurable
      (fun z : InitializationCoordinate n r → ℝ ↦ ∑ j, a j * z (.hiddenWeight i j)) := by
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.mul (measurable_pi_apply _)
  have henergy_meas : Measurable energy := by
    apply Finset.measurable_sum
    intro i _
    exact (hcoordinate_meas i).pow_const 2
  have henergy_nonneg (z : InitializationCoordinate n r → ℝ) : 0 ≤ energy z := by
    dsimp [energy]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hs_nonpos : s ≤ 0 := by
    dsimp [s]
    linarith
  have hkernel_meas : Measurable (fun z ↦ Real.exp (s * energy z)) :=
    Real.measurable_exp.comp (measurable_const.mul henergy_meas)
  have hkernel_integrable : Integrable (fun z ↦ Real.exp (s * energy z)) μ := by
    apply Integrable.of_bound hkernel_meas.aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hs_nonpos (henergy_nonneg z))
  have hmgf : mgf energy μ s =
      ∏ _ : Fin r, (Real.sqrt (1 + c * (Real.toNNReal ((trainableVariance n : ℝ) *
        ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
    unfold mgf
    calc
      ∫ z, Real.exp (s * energy z) ∂μ =
          ∫ z, Real.exp (-(c * ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2)) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            congr 1
            dsimp [s, energy]
            calc
              -(c / 2) * ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 =
                  ∑ i, -(c / 2) * (∑ j, a j * z (.hiddenWeight i j)) ^ 2 := by
                    rw [Finset.mul_sum]
              _ = ∑ i, -(c * ((∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2)) := by
                apply Finset.sum_congr rfl
                intro i _
                ring
              _ = -(∑ i, c * ((∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2)) := by
                rw [← Finset.sum_neg_distrib]
              _ = -(c * ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2) := by
                rw [Finset.mul_sum]
      _ = ∏ _ : Fin r, (Real.sqrt (1 + c * (Real.toNNReal ((trainableVariance n : ℝ) *
          ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
        simpa only [μ] using
          initialization_hiddenWeight_rows_weighted_integral_exp_neg_mul_sq_sum_div_two n r a c hc
  change μ.real {z | energy z ≤ threshold} ≤ _
  calc
    μ.real {z | energy z ≤ threshold} ≤ Real.exp (-s * threshold) * mgf energy μ s :=
      measure_le_le_exp_mul_mgf threshold hs_nonpos hkernel_integrable
    _ = Real.exp (c * threshold / 2) *
        ∏ _ : Fin r, (Real.sqrt (1 + c * (Real.toNNReal ((trainableVariance n : ℝ) *
          ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
      rw [hmgf]
      congr 2
      dsimp [s]
      ring

end

end MMNNTrain
