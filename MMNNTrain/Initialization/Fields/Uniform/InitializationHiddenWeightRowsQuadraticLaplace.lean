import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenWeightRowQuadraticLaplace
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
The exact finite-row Gaussian quadratic profile at initialization.

For deterministic coefficients, the independent initialized hidden-weight
rows factor the quadratic Laplace transform into the literal finite product
of their one-row transforms.  This is an exact raw initialization identity;
it asserts no lower chord, shell, empirical, or adaptive estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The deterministic linear functional selecting one row from a finite
hidden-weight matrix. -/
noncomputable def initializationHiddenWeightRowLinearMap (n r : ℕ) (a : Fin n → ℝ) (i : Fin r) :
    (Fin r × Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j, a j • ContinuousLinearMap.proj (i, j)

/-- The simultaneous family of deterministic hidden-row linear functionals. -/
noncomputable def initializationHiddenWeightRowsLinearMap (n r : ℕ) (a : Fin n → ℝ) :
    (Fin r × Fin n → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi (initializationHiddenWeightRowLinearMap n r a)

/-- Evaluation of the deterministic row-linear map is the literal row sum. -/
theorem initializationHiddenWeightRowLinearMap_apply
    (n r : ℕ) (a : Fin n → ℝ) (w : Fin r × Fin n → ℝ) (i : Fin r) :
    initializationHiddenWeightRowLinearMap n r a i w = ∑ j, a j * w (i, j) := by
  simp [initializationHiddenWeightRowLinearMap]

/-- The deterministic weighted linear forms of all initialized hidden-weight
rows are jointly independent.  The proof uses their jointly Gaussian linear
image and verifies vanishing cross-row covariance from scalar-product
independence. -/
theorem initialization_hiddenWeight_rows_weighted_iIndepFun
    (n r : ℕ) (a : Fin n → ℝ) :
    iIndepFun (fun i (z : InitializationCoordinate n r → ℝ) =>
      ∑ j, a j * z (.hiddenWeight i j))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hentry : iIndepFun (fun (p : Fin r × Fin n) (z : InitializationCoordinate n r → ℝ) =>
      z (.hiddenWeight p.1 p.2)) μ := by
    apply (initialization_iIndepFun n r).precomp
    rintro ⟨i, j⟩ ⟨k, l⟩ hpq
    change InitializationCoordinate.hiddenWeight i j = InitializationCoordinate.hiddenWeight k l at hpq
    injection hpq with hik hjl
    subst k
    subst l
    rfl
  have hgaussian : HasGaussianLaw (fun z (p : Fin r × Fin n) => z (.hiddenWeight p.1 p.2)) μ :=
    hentry.hasGaussianLaw (fun p =>
      (initialization_hiddenWeight_hasLaw n r p.1 p.2).hasGaussianLaw)
  have hgaussianRows : HasGaussianLaw (fun z i => ∑ j, a j * z (.hiddenWeight i j)) μ := by
    refine (hgaussian.map_fun (initializationHiddenWeightRowsLinearMap n r a)).congr
      (Filter.Eventually.of_forall ?_)
    intro z
    funext i
    simp [initializationHiddenWeightRowsLinearMap, initializationHiddenWeightRowLinearMap]
  apply hgaussianRows.iIndepFun_of_covariance_eq_zero
  intro i k hik
  rw [covariance_fun_sum_fun_sum]
  · apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro l _
    rw [covariance_const_mul_left, covariance_const_mul_right]
    rw [(initialization_indepFun n r (by
      intro h
      cases h
      exact hik rfl)).covariance_eq_zero]
    · ring
    · exact (initialization_hiddenWeight_hasLaw n r i j).hasGaussianLaw.memLp_two
    · exact (initialization_hiddenWeight_hasLaw n r k l).hasGaussianLaw.memLp_two
  · exact fun j =>
      (initialization_hiddenWeight_hasLaw n r i j).hasGaussianLaw.memLp_two.const_mul _
  · exact fun l =>
      (initialization_hiddenWeight_hasLaw n r k l).hasGaussianLaw.memLp_two.const_mul _

/-- The quadratic Laplace transform of deterministic weighted hidden-row
linear forms is the product of the exact one-row transforms. -/
theorem initialization_hiddenWeight_rows_weighted_integral_exp_neg_mul_sq_sum_div_two
    (n r : ℕ) (a : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    ∫ z, Real.exp (-(c * ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2))
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      ∏ _ : Fin r, (Real.sqrt (1 + c * (Real.toNNReal ((trainableVariance n : ℝ) *
        ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => ∑ j, a j * z (.hiddenWeight i j)
  change ∫ z, Real.exp (-(c * ∑ i, (X i z) ^ 2 / 2)) ∂μ = _
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initialization_hiddenWeight_rows_weighted_iIndepFun n r a
  have hmeas (i : Fin r) : AEStronglyMeasurable
      (fun z => Real.exp (-(c * (X i z) ^ 2 / 2))) μ := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hY : iIndepFun (fun i z => Real.exp (-(c * (X i z) ^ 2 / 2))) μ :=
    hX.comp (fun _ x => Real.exp (-(c * x ^ 2 / 2))) (fun _ => by fun_prop)
  calc
    ∫ z, Real.exp (-(c * ∑ i, (X i z) ^ 2 / 2)) ∂μ =
        ∫ z, ∏ i, Real.exp (-(c * (X i z) ^ 2 / 2)) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.sum_neg_distrib]
          congr 1
          calc
            c * (∑ i, (X i z) ^ 2 / 2) =
                ∑ i, c * ((X i z) ^ 2 / 2) := by
                  rw [Finset.mul_sum Finset.univ]
            _ = ∑ i, c * (X i z) ^ 2 / 2 := by
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
    _ = ∏ i, ∫ z, Real.exp (-(c * (X i z) ^ 2 / 2)) ∂μ :=
      hY.integral_fun_prod_eq_prod_integral hmeas
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [X, μ] using
        initialization_hiddenWeight_row_weighted_integral_exp_neg_mul_sq_div_two n r i a c hc

/-- Below the exact one-row variance threshold, the positive quadratic Laplace
transform of deterministic initialized hidden-row forms factors over rows. -/
theorem initialization_hiddenWeight_rows_weighted_integral_exp_mul_sq_sum_div_two
    (n r : ℕ) (a : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hcv : c * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j, a j ^ 2) : ℝ) < 1) :
    ∫ z, Real.exp (c * ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      ∏ _ : Fin r, (Real.sqrt (1 - c * (Real.toNNReal ((trainableVariance n : ℝ) *
        ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => ∑ j, a j * z (.hiddenWeight i j)
  change ∫ z, Real.exp (c * ∑ i, (X i z) ^ 2 / 2) ∂μ = _
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initialization_hiddenWeight_rows_weighted_iIndepFun n r a
  have hmeas (i : Fin r) : AEStronglyMeasurable
      (fun z => Real.exp (c * (X i z) ^ 2 / 2)) μ := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hY : iIndepFun (fun i z => Real.exp (c * (X i z) ^ 2 / 2)) μ :=
    hX.comp (fun _ x => Real.exp (c * x ^ 2 / 2)) (fun _ => by fun_prop)
  calc
    ∫ z, Real.exp (c * ∑ i, (X i z) ^ 2 / 2) ∂μ =
        ∫ z, ∏ i, Real.exp (c * (X i z) ^ 2 / 2) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          rw [← Real.exp_sum]
          congr 1
          calc
            c * (∑ i, (X i z) ^ 2 / 2) =
                ∑ i, c * ((X i z) ^ 2 / 2) := by
                  rw [Finset.mul_sum]
            _ = ∑ i, c * (X i z) ^ 2 / 2 := by
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
    _ = ∏ i, ∫ z, Real.exp (c * (X i z) ^ 2 / 2) ∂μ :=
      hY.integral_fun_prod_eq_prod_integral hmeas
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [X, μ] using
        initialization_hiddenWeight_row_weighted_integral_exp_mul_sq_div_two n r i a c hc hcv

/-- Below the exact one-row variance threshold, the positive quadratic
Laplace integrand of all deterministic initialized hidden-row forms is
integrable. -/
theorem initialization_hiddenWeight_rows_weighted_integrable_exp_mul_sq_sum_div_two
    (n r : ℕ) (a : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hcv : c * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j, a j ^ 2) : ℝ) < 1) :
    Integrable (fun z ↦ Real.exp (c * ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => ∑ j, a j * z (.hiddenWeight i j)
  let Q : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => (X i z) ^ 2 / 2
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initialization_hiddenWeight_rows_weighted_iIndepFun n r a
  have hXmeas (i : Fin r) : Measurable (X i) := by
    dsimp only [X]
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.mul (measurable_pi_apply _)
  have hQ : iIndepFun Q μ :=
    hX.comp (fun _ x ↦ x ^ 2 / 2) (fun _ ↦ by fun_prop)
  have hQmeas (i : Fin r) : Measurable (Q i) := by
    dsimp only [Q]
    exact (hXmeas i).pow_const 2 |>.div_const 2
  have hrow (i : Fin r) : Integrable (fun z ↦ Real.exp (c * Q i z)) μ := by
    dsimp only [Q, X]
    convert initialization_hiddenWeight_row_weighted_integrable_exp_mul_sq_div_two
      n r i a c hc hcv using 1
    ring
  have hsum := hQ.integrable_exp_mul_sum hQmeas (s := Finset.univ)
    (fun i _ ↦ hrow i)
  change Integrable (fun z ↦ Real.exp (c * ∑ i, Q i z)) μ
  simpa only [Finset.sum_apply] using hsum

end

end MMNNTrain
