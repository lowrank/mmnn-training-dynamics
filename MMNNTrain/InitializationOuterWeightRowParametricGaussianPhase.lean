import MMNNTrain.InitializationOuterWeightRowParametricLinearTail
import MMNNTrain.InitializationRowVariance
import MMNNTrain.GaussianPhaseMoments

/-!
Exact Gaussian phase averaging for a single initialized outer-weight row.

The coefficient vector may be any measurable function of the complete
complementary row environment.  This is a pointwise statement about the
explicit conditional kernel at initialization; it does not condition on a
quantity produced by an adaptive trajectory.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A deterministic linear combination of one initialized outer-weight row
is Gaussian. -/
theorem initialization_outerWeight_row_weighted_hasGaussianLaw
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ) :
    HasGaussianLaw (fun z : InitializationCoordinate n r → ℝ =>
      ∑ i, a i * z (.outerWeight k i))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hRaw : iIndepFun (fun i (z : InitializationCoordinate n r → ℝ) =>
      z (.outerWeight k i)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro i j hij
    injection hij
  have hScaled : iIndepFun (fun i (z : InitializationCoordinate n r → ℝ) =>
      a i * z (.outerWeight k i)) μ := by
    change iIndepFun (fun i => (fun x => a i * x) ∘
      fun z : InitializationCoordinate n r → ℝ => z (.outerWeight k i)) μ
    exact hRaw.comp (fun i x => a i * x) (fun i => measurable_const_mul (a i))
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
    hScaled.hasGaussianLaw_fun_sum (fun i =>
      (initialization_outerWeight_hasLaw n r k i).hasGaussianLaw.fun_smul (a i))

/-- A deterministic linear combination of one initialized outer-weight row
is centered. -/
theorem initialization_outerWeight_row_weighted_mean
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ) :
    ∫ z, (∑ i, a i * z (.outerWeight k i))
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = 0 := by
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i hi
    rw [integral_const_mul, initialization_outerWeight_mean]
    ring
  · intro i hi
    exact (initialization_outerWeight_hasLaw n r k i).hasGaussianLaw.integrable.const_mul (a i)

/-- A shifted real Gaussian has the displayed cosine characteristic moment. -/
theorem integral_cos_add_gaussianReal (m : ℝ) (v : NNReal) (a : ℝ) :
    ∫ x, Real.cos (a + x) ∂gaussianReal m v =
      Real.exp (-((v : ℝ) / 2)) * Real.cos (a + m) := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ => x + m) = gaussianReal m v := by
    simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := v) m
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  calc
    ∫ x, Real.cos (a + (x + m)) ∂gaussianReal 0 v =
        ∫ x, Real.cos ((a + m) + 1 * x) ∂gaussianReal 0 v := by
          apply integral_congr_ae
          filter_upwards with x
          congr 1
          ring
    _ = Real.exp (-((v : ℝ) / 2)) * Real.cos (a + m) := by
      simpa using integral_cos_add_mul_gaussianReal_zero v (a + m) 1

/-- Pointwise in the complementary environment, integrating a cosine of a
row-linear Gaussian phase gives its exact characteristic factor. -/
theorem initializationOuterWeightRowParametricLinearConditionalKernel_integral_cos_add
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℝ)
    (ha : Measurable a)
    (b : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → ℝ)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    ∫ x, Real.cos (b e + x)
      ∂initializationOuterWeightRowParametricLinearConditionalKernel n r k a e =
      Real.exp (-(((outerWeightVariance r : ℝ) * ∑ i, (a e i) ^ 2) / 2)) *
        Real.cos (b e) := by
  rw [initializationOuterWeightRowParametricLinearConditionalKernel_apply n r k a ha e]
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let L : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    ∑ i, a e i * z (.outerWeight k i)
  have hL : (fun z : InitializationCoordinate n r → ℝ =>
      outerWeightRowLinearFunctional r (a e)
        (initializationOuterWeightRowVector n r k z)) = L := by
    funext z
    rfl
  rw [hL]
  have hGaussian := initialization_outerWeight_row_weighted_hasGaussianLaw n r k (a e)
  rw [hGaussian.map_eq_gaussianReal, integral_cos_add_gaussianReal]
  have hmean := initialization_outerWeight_row_weighted_mean n r k (a e)
  have hvariance := initialization_outerWeight_row_weighted_variance n r k (a e)
  have hnonneg : 0 ≤ (outerWeightVariance r : ℝ) * ∑ i, (a e i) ^ 2 := by
    apply mul_nonneg
    · exact NNReal.zero_le_coe
    · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [hmean, hvariance, Real.coe_toNNReal _ hnonneg]
  simp

end

end MMNNTrain
