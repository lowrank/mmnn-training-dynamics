import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowParametricLinearTail
import MMNNTrain.Model.Initialization.InitializationRowVariance
import MMNNTrain.Scaffold.Probability.Gaussian.GaussianPhaseMoments
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance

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

/-- A coordinate of an initialized Gaussian row paired with the sine of any
nonzero linear functional has its covariance-weighted Gaussian characteristic
moment. This is the weighted population-kernel input in Step 1 of
`lem: deterministic tube renewal`. -/
theorem integral_initializationOuterWeightCoordinate_mul_sin_linear
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ) (j : Fin r) (t : ℝ)
    (ha : 0 < ∑ i, a i ^ 2) :
    ∫ z, z (.outerWeight k j) *
      Real.sin (t * ∑ i, a i * z (.outerWeight k i))
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (outerWeightVariance r : ℝ) * a j * t *
        Real.exp (-((outerWeightVariance r : ℝ) * (∑ i, a i ^ 2) * t ^ 2 / 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z ↦ z (.outerWeight k i)
  let Y : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦ ∑ i, a i * X i z
  let S : ℝ := ∑ i, a i ^ 2
  let v : ℝ := outerWeightVariance r
  let V : ℝ := v * S
  have hRaw : iIndepFun X μ := by
    apply (initialization_iIndepFun n r).precomp
    intro i i' h
    injection h
  have hRow : HasGaussianLaw (fun z i ↦ X i z) μ := by
    exact hRaw.hasGaussianLaw fun i ↦
      (initialization_outerWeight_hasLaw n r k i).hasGaussianLaw
  let L : (Fin r → ℝ) →L[ℝ] ℝ :=
    ∑ i, a i • (ContinuousLinearMap.proj i)
  have hPair : HasGaussianLaw (fun z ↦ (X j z, Y z)) μ := by
    apply (hRow.map_fun ((ContinuousLinearMap.proj j).prod L)).congr
    filter_upwards with z
    simp [Y, X, L]
  have hXmem (i : Fin r) : MemLp (X i) 2 μ :=
    (initialization_outerWeight_hasLaw n r k i).hasGaussianLaw.memLp_two
  have hYlaw : HasGaussianLaw Y μ :=
    initialization_outerWeight_row_weighted_hasGaussianLaw n r k a
  have hYmem : MemLp Y 2 μ := hYlaw.memLp_two
  have hYint : Integrable Y μ := hYlaw.integrable
  have hMeanX : ∫ z, X j z ∂μ = 0 := by
    exact initialization_outerWeight_mean n r k j
  have hMeanY : ∫ z, Y z ∂μ = 0 := by
    exact initialization_outerWeight_row_weighted_mean n r k a
  have hVarY : Var[Y; μ] = v * S := by
    simpa [Y, X, v, S] using initialization_outerWeight_row_weighted_variance n r k a
  have hCov : cov[X j, Y; μ] = v * a j := by
    have hTerm (i : Fin r) : MemLp (fun z ↦ a i * X i z) 2 μ :=
      (hXmem i).const_mul (a i)
    have hYsum : Y = ∑ i, (fun z ↦ a i * X i z) := by
      funext z
      simp [Y, Finset.sum_apply]
    calc
      cov[X j, Y; μ] = cov[X j, ∑ i, (fun z ↦ a i * X i z); μ] := by rw [hYsum]
      _ = ∑ i, cov[X j, fun z ↦ a i * X i z; μ] :=
        covariance_sum_right hTerm (hXmem j)
      _ = v * a j := by
        have hEach (i : Fin r) :
            cov[X j, fun z ↦ a i * X i z; μ] =
              if i = j then v * a j else 0 := by
          by_cases hij : i = j
          · subst i
            rw [covariance_const_mul_right, covariance_self (hXmem j).aemeasurable,
              initialization_outerWeight_variance]
            simp [v]
            ring
          · rw [covariance_const_mul_right]
            have hind : X j ⟂ᵢ[μ] X i := (hRaw.indepFun hij).symm
            rw [hind.covariance_eq_zero (hXmem j) (hXmem i)]
            simp [hij]
        rw [Finset.sum_congr rfl (fun i _ ↦ hEach i)]
        simp [v]
  have hXint : Integrable (X j) μ :=
    (initialization_outerWeight_hasLaw n r k j).hasGaussianLaw.integrable
  have hr : 0 < r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst r
    norm_num [S] at ha
  have hvpos : 0 < v := by
    dsimp [v]
    rw [outerWeightVariance_coe]
    exact one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hr))
  have hVnonneg : 0 ≤ V := by
    dsimp [V, S]
    exact mul_nonneg hvpos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hVpos : 0 < V := by
    dsimp [V, S]
    exact mul_pos hvpos ha
  let Z : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ S * X j z - a j * Y z
  let L₁ : ℝ × ℝ →L[ℝ] ℝ :=
    S • ContinuousLinearMap.fst ℝ ℝ ℝ - (a j) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hZY : HasGaussianLaw (fun z ↦ (Z z, Y z)) μ := by
    apply (hPair.map_fun (L₁.prod L₂)).congr
    filter_upwards with z
    simp [Z, L₁, L₂]
  have hCovZY : cov[Z, Y; μ] = 0 := by
    dsimp [Z]
    rw [covariance_fun_sub_left ((hXmem j).const_mul S) (hYmem.const_mul (a j)) hYmem,
      covariance_const_mul_left, covariance_const_mul_left, hCov, covariance_self
        hYlaw.aemeasurable, hVarY]
    ring
  have hIndepZY : Z ⟂ᵢ[μ] Y := hZY.indepFun_of_covariance_eq_zero hCovZY
  have hZmean : ∫ z, Z z ∂μ = 0 := by
    dsimp [Z]
    rw [integral_sub (hXint.const_mul S) (hYint.const_mul (a j)),
      integral_const_mul, integral_const_mul, hMeanX, hMeanY]
    ring
  have hSinStrong : AEStronglyMeasurable (fun z ↦ Real.sin (t * Y z)) μ := by
    fun_prop
  have hSinBound : ∀ᵐ z ∂μ, ‖Real.sin (t * Y z)‖ ≤ 1 := by
    filter_upwards with z
    simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (t * Y z)
  have hSinInt : Integrable (fun z ↦ Real.sin (t * Y z)) μ :=
    Integrable.of_bound hSinStrong 1 hSinBound
  have hIndepSin : Z ⟂ᵢ[μ] (fun z ↦ Real.sin (t * Y z)) := by
    simpa [Function.comp_def] using
      (hIndepZY.comp (φ := fun x : ℝ ↦ x)
        (ψ := fun x : ℝ ↦ Real.sin (t * x)) measurable_id (by fun_prop))
  have hZSin : ∫ z, Z z * Real.sin (t * Y z) ∂μ = 0 := by
    calc
      ∫ z, Z z * Real.sin (t * Y z) ∂μ =
          (∫ z, Z z ∂μ) * (∫ z, Real.sin (t * Y z) ∂μ) := by
        simpa only [Pi.mul_apply] using hIndepSin.integral_mul_eq_mul_integral
          hZY.fst.aemeasurable.aestronglyMeasurable hSinStrong
      _ = 0 := by rw [hZmean]; ring
  have hXSinInt : Integrable (fun z ↦ X j z * Real.sin (t * Y z)) μ :=
    hXint.mul_bdd hSinStrong hSinBound
  have hYSinInt : Integrable (fun z ↦ Y z * Real.sin (t * Y z)) μ :=
    hYint.mul_bdd hSinStrong hSinBound
  have hRelation :
      S * (∫ z, X j z * Real.sin (t * Y z) ∂μ) =
        a j * (∫ z, Y z * Real.sin (t * Y z) ∂μ) := by
    have hIntegrand :
        (fun z ↦ Z z * Real.sin (t * Y z)) =
          (fun z ↦ S * (X j z * Real.sin (t * Y z)) -
            a j * (Y z * Real.sin (t * Y z))) := by
      funext z
      simp only [Z]
      ring
    rw [hIntegrand, integral_sub (hXSinInt.const_mul S) (hYSinInt.const_mul (a j)),
      integral_const_mul, integral_const_mul] at hZSin
    linarith
  have hYGaussian : μ.map Y = gaussianReal 0 V.toNNReal := by
    calc
      μ.map Y = gaussianReal (∫ z, Y z ∂μ) (Var[Y; μ].toNNReal) := hYlaw.map_eq_gaussianReal
      _ = gaussianReal 0 V.toNNReal := by rw [hMeanY, hVarY]
  have hGaussianId : Integrable id (gaussianReal 0 V.toNNReal) := by
    exact (inferInstance : IsGaussian (gaussianReal 0 V.toNNReal)).integrable_id
  have hGaussianSinStrong :
      AEStronglyMeasurable (fun x : ℝ ↦ Real.sin (t * x)) (gaussianReal 0 V.toNNReal) := by
    fun_prop
  have hGaussianSinBound :
      ∀ᵐ x ∂(gaussianReal 0 V.toNNReal), ‖Real.sin (t * x)‖ ≤ 1 := by
    filter_upwards with x
    simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (t * x)
  have hGaussianProduct :
      Integrable (fun x : ℝ ↦ x * Real.sin (t * x)) (gaussianReal 0 V.toNNReal) :=
    hGaussianId.mul_bdd hGaussianSinStrong hGaussianSinBound
  have hGaussianProductMap :
      AEStronglyMeasurable (fun x : ℝ ↦ x * Real.sin (t * x)) (μ.map Y) := by
    rw [hYGaussian]
    exact hGaussianProduct.aestronglyMeasurable
  have hYSin : ∫ z, Y z * Real.sin (t * Y z) ∂μ =
      V * t * Real.exp (- (V * t ^ 2 / 2)) := by
    calc
      ∫ z, Y z * Real.sin (t * Y z) ∂μ =
          ∫ x, x * Real.sin (t * x) ∂(μ.map Y) := by
            exact (integral_map hYlaw.aemeasurable hGaussianProductMap).symm
      _ = ∫ x, x * Real.sin (t * x) ∂gaussianReal 0 V.toNNReal := by rw [hYGaussian]
      _ = V * t * Real.exp (- (V * t ^ 2 / 2)) := by
        rw [integral_x_mul_sin_mul_gaussianReal_zero, Real.coe_toNNReal _ hVnonneg]
  have hTarget := hRelation
  rw [hYSin] at hTarget
  have hSpos : 0 < S := ha
  calc
    ∫ z, z (.outerWeight k j) *
        Real.sin (t * ∑ i, a i * z (.outerWeight k i)) ∂μ =
      ∫ z, X j z * Real.sin (t * Y z) ∂μ := by rfl
    _ = v * a j * t * Real.exp (- (V * t ^ 2 / 2)) := by
      dsimp [V, v, S] at hTarget ⊢
      dsimp [X, Y] at hTarget ⊢
      field_simp [ne_of_gt hSpos] at hTarget ⊢
      nlinarith [hTarget]

end

end MMNNTrain
