import MMNNTrain.InitializationSignedQuadraticGaussianChernoff

/-!
# Rank-dimensional lower tail for an isotropic Gaussian family

The negative Laplace transform retains the full number of independent
Gaussian directions.  This is the finite-dimensional chi-square input for
normal-projection lower bounds on a compactified chord grid.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Exact negative Laplace transform for `d` independent centered Gaussian
coordinates with common variance `v`. -/
theorem integral_exp_neg_gaussian_sq_sum_div_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (X : Fin d → Ω → ℝ) (v : NNReal)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 v) P)
    (hindep : iIndepFun X P) (c : ℝ) (hc : 0 ≤ c) :
    ∫ ω, Real.exp (-(c * ∑ i, (X i ω) ^ 2 / 2)) ∂P =
      (Real.sqrt (1 + c * (v : ℝ)))⁻¹ ^ d := by
  let Q : Fin d → Ω → ℝ := fun i ω ↦ -(c * (X i ω) ^ 2 / 2)
  have hQ : iIndepFun Q P :=
    hindep.comp (fun _ x ↦ -(c * x ^ 2 / 2)) (fun _ ↦ by fun_prop)
  have hY : iIndepFun (fun i ω ↦ Real.exp (Q i ω)) P :=
    hQ.comp (fun _ x ↦ Real.exp x) (fun _ ↦ by fun_prop)
  have hmeas (i : Fin d) : AEStronglyMeasurable (fun ω ↦ Real.exp (Q i ω)) P := by
    dsimp only [Q]
    exact ((AEMeasurable.const_mul ((hlaw i).aemeasurable.pow_const 2) c).div_const 2).neg.exp
      |>.aestronglyMeasurable
  have hcoord (i : Fin d) :
      ∫ ω, Real.exp (Q i ω) ∂P =
        (Real.sqrt (1 + c * (v : ℝ)))⁻¹ := by
    have htransform : AEStronglyMeasurable
        (fun x : ℝ ↦ Real.exp (-(c * x ^ 2 / 2))) (gaussianReal 0 v) := by
      fun_prop
    calc
      ∫ ω, Real.exp (Q i ω) ∂P =
          ∫ x : ℝ, Real.exp (-(c * x ^ 2 / 2)) ∂gaussianReal 0 v := by
        simpa only [Q, Function.comp_apply] using (hlaw i).integral_comp htransform
      _ = (Real.sqrt (1 + c * (v : ℝ)))⁻¹ := by
        have hav : (-c) * (v : ℝ) < 1 := by
          have hv : 0 ≤ (v : ℝ) := v.property
          nlinarith
        convert integral_exp_signed_mul_sq_div_two_gaussianReal_zero (-c) v hav using 1 <;>
          ring_nf
  calc
    ∫ ω, Real.exp (-(c * ∑ i, (X i ω) ^ 2 / 2)) ∂P =
        ∫ ω, ∏ i, Real.exp (Q i ω) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [← Real.exp_sum]
      congr 1
      dsimp only [Q]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ∏ i, ∫ ω, Real.exp (Q i ω) ∂P :=
      hY.integral_fun_prod_eq_prod_integral hmeas
    _ = (Real.sqrt (1 + c * (v : ℝ)))⁻¹ ^ d := by
      simp_rw [hcoord]
      simp

/-- Rank-dimensional chi-square lower tail, in an exact negative-Laplace
form.  In particular its multiplicative factor decays exponentially in
`d` whenever the threshold is a small fraction of `d * v`. -/
theorem measureReal_gaussian_sq_sum_le_chernoff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (X : Fin d → Ω → ℝ) (v : NNReal)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 v) P)
    (hindep : iIndepFun X P) {c threshold : ℝ} (hc : 0 ≤ c) :
    P.real {ω | ∑ i, (X i ω) ^ 2 ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * (v : ℝ)))⁻¹ ^ d := by
  let E : Ω → ℝ := fun ω ↦ ∑ i, (X i ω) ^ 2
  have hEmeas : AEMeasurable E P := by
    dsimp only [E]
    convert (Finset.aemeasurable_sum (Finset.univ : Finset (Fin d))
      (fun i _ ↦ (hlaw i).aemeasurable.pow_const 2)) using 1
    funext ω
    simp only [Finset.sum_apply]
  have hInt : Integrable (fun ω ↦ Real.exp ((-c / 2) * E ω)) P := by
    apply Integrable.of_bound ((AEMeasurable.const_mul hEmeas (-c / 2)).exp.aestronglyMeasurable)
      1
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hnonneg : 0 ≤ E ω := by
      dsimp only [E]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  have hLaplace := integral_exp_neg_gaussian_sq_sum_div_two X v hlaw hindep c hc
  have hmgf : mgf E P (-c / 2) =
      (Real.sqrt (1 + c * (v : ℝ)))⁻¹ ^ d := by
    unfold mgf
    calc
      ∫ ω, Real.exp ((-c / 2) * E ω) ∂P =
          ∫ ω, Real.exp (-(c * ∑ i, (X i ω) ^ 2 / 2)) ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        congr 1
        dsimp only [E]
        have hsum : (∑ i, (X i ω) ^ 2 / 2) = (∑ i, (X i ω) ^ 2) / 2 := by
          rw [Finset.sum_div]
        rw [hsum]
        ring
      _ = _ := hLaplace
  have hchernoff := measure_le_le_exp_mul_mgf
    (X := E) threshold (by linarith : -c / 2 ≤ 0) hInt
  calc
    P.real {ω | ∑ i, (X i ω) ^ 2 ≤ threshold} =
        P.real {ω | E ω ≤ threshold} := rfl
    _ ≤ Real.exp (-(-c / 2) * threshold) * mgf E P (-c / 2) := hchernoff
    _ = Real.exp (c * threshold / 2) *
          (Real.sqrt (1 + c * (v : ℝ)))⁻¹ ^ d := by rw [hmgf]; ring

#print axioms measureReal_gaussian_sq_sum_le_chernoff

/-- The same rank-dimensional lower tail, supplied by an isotropic covariance
certificate for a jointly Gaussian vector.  This form is suited to the
orthonormal coordinates of a normal projection. -/
theorem measureReal_isotropicGaussian_sq_sum_le_chernoff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (X : Fin d → Ω → ℝ) (v : NNReal)
    (hGaussian : HasGaussianLaw (fun ω ↦ fun i ↦ X i ω) P)
    (hmean : ∀ i, P[X i] = 0)
    (hcov : ∀ i j : Fin d,
      cov[X i, X j; P] = if i = j then (v : ℝ) else 0)
    {c threshold : ℝ} (hc : 0 ≤ c) :
    P.real {ω | ∑ i, (X i ω) ^ 2 ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * (v : ℝ)))⁻¹ ^ d := by
  have hindep : iIndepFun X P :=
    hGaussian.iIndepFun_of_covariance_eq_zero (fun i j hij ↦ by
      rw [hcov i j, if_neg hij])
  have hlaw (i : Fin d) : HasLaw (X i) (gaussianReal 0 v) P := by
    have hcoord := hGaussian.eval i
    have hvar : Var[X i; P] = (v : ℝ) := by
      rw [← covariance_self hcoord.aemeasurable, hcov i i, if_pos rfl]
    refine ⟨hcoord.aemeasurable, ?_⟩
    rw [hcoord.map_eq_gaussianReal, hmean i, hvar]
    congr 1
    exact Real.toNNReal_coe
  exact measureReal_gaussian_sq_sum_le_chernoff X v hlaw hindep hc

#print axioms measureReal_isotropicGaussian_sq_sum_le_chernoff

end

end MMNNTrain
