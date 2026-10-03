import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticCenteredSymmetricReduction
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPSDMatrixSpectralData
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeQuadraticLaplace

/-!
Signed scalar quadratic Gaussian Laplace transform, the first missing input
for concentration of the centered symmetric literal score remainder.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The centered Gaussian quadratic Laplace identity holds for signed
coefficients throughout the exact integrability domain. -/
theorem integral_exp_signed_mul_sq_div_two_gaussianReal_zero
    (a : ℝ) (v : NNReal) (hav : a * (v : ℝ) < 1) :
    ∫ x, Real.exp (a * x ^ 2 / 2) ∂gaussianReal 0 v =
      (Real.sqrt (1 - a * (v : ℝ)))⁻¹ := by
  by_cases ha : 0 ≤ a
  · exact integral_exp_mul_sq_div_two_gaussianReal_zero a ha v hav
  · have hneg : 0 ≤ -a := by linarith
    have hrewrite (x : ℝ) : a * x ^ 2 / 2 = -((-a) * x ^ 2 / 2) := by ring
    simp_rw [hrewrite]
    have h := integral_exp_neg_mul_sq_div_two_gaussianReal_zero (-a) hneg v
    convert h using 1; ring_nf

/-- Integrability of the signed quadratic exponential on the same exact
domain as its Laplace transform. -/
theorem integrable_exp_signed_mul_sq_div_two_gaussianReal_zero
    (a : ℝ) (v : NNReal) (hav : a * (v : ℝ) < 1) :
    Integrable (fun x : ℝ ↦ Real.exp (a * x ^ 2 / 2)) (gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var]
    apply integrable_dirac
    finiteness
  have hv' : 0 < (v : ℝ) := by positivity
  have hone : 0 < 1 - a * (v : ℝ) := sub_pos.mpr hav
  have hb : 0 < (1 - a * (v : ℝ)) / (2 * (v : ℝ)) := by positivity
  rw [gaussianReal_of_var_ne_zero _ hv]
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 v)
    (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
  have hpoint :
      (fun x : ℝ ↦ (gaussianPDF 0 v x).toReal • Real.exp (a * x ^ 2 / 2)) =
        fun x ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-((1 - a * (v : ℝ)) / (2 * (v : ℝ)) * x ^ 2)) := by
    funext x
    rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hpoint]
  simpa only [neg_mul] using
    (integrable_exp_neg_mul_sq hb).const_mul
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹

/-- Exact product Laplace transform for arbitrary signed spectral weights. -/
theorem initialization_standardizedOutputAmplitude_integral_exp_signed_weighted_sq_sum_div_two
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) (c : ℝ)
    (hcv : ∀ k, c * weight k * (1 / 3 : ℝ) < 1) :
    ∫ z, Real.exp (c * ∑ k, weight k *
      initializationStandardizedOutputAmplitudeVector n r z k ^ 2 / 2)
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  change ∫ z, Real.exp (c * ∑ k, weight k * (X k z) ^ 2 / 2) ∂μ = _
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_iIndepFun n r
  have hXmeas (k : Fin n) : Measurable (X k) := by
    simpa [X, Function.comp_def, initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector] using
      (continuous_const_mul (Real.sqrt (n : ℝ))).measurable.comp
        (measurable_pi_apply (.outputAmplitude k : InitializationCoordinate n r))
  have hmeas (k : Fin n) : AEStronglyMeasurable
      (fun z ↦ Real.exp (c * weight k * (X k z) ^ 2 / 2)) μ := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hY : iIndepFun (fun k z ↦ Real.exp (c * weight k * (X k z) ^ 2 / 2)) μ :=
    hX.comp (fun k x ↦ Real.exp (c * weight k * x ^ 2 / 2)) (fun _ ↦ by fun_prop)
  calc
    ∫ z, Real.exp (c * ∑ k, weight k * (X k z) ^ 2 / 2) ∂μ =
        ∫ z, ∏ k, Real.exp (c * weight k * (X k z) ^ 2 / 2) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = ∏ k, ∫ z, Real.exp (c * weight k * (X k z) ^ 2 / 2) ∂μ :=
      hY.integral_fun_prod_eq_prod_integral hmeas
    _ = ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
      apply Finset.prod_congr rfl
      intro k _
      have hlaw := initialization_standardizedOutputAmplitude_hasLaw n r hn k
      have htransform : AEStronglyMeasurable
          (fun x ↦ Real.exp (c * weight k * x ^ 2 / 2))
          (gaussianReal 0 (1 / 3 : NNReal)) := by
        fun_prop
      calc
        ∫ z, Real.exp (c * weight k * (X k z) ^ 2 / 2) ∂μ =
            ∫ x, Real.exp (c * weight k * x ^ 2 / 2)
              ∂gaussianReal 0 (1 / 3 : NNReal) := by
                simpa only [X, μ, Function.comp_apply] using hlaw.integral_comp htransform
        _ = (Real.sqrt (1 - (c * weight k) * ((1 / 3 : NNReal) : ℝ)))⁻¹ :=
          integral_exp_signed_mul_sq_div_two_gaussianReal_zero
            (c * weight k) (1 / 3 : NNReal) (by
              have h := hcv k
              norm_num at h ⊢
              exact h)
        _ = (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by norm_num

/-- Finite signed weighted-square exponentials are integrable whenever each
spectral coordinate lies below its positive-Laplace singularity. -/
theorem initialization_standardizedOutputAmplitude_integrable_exp_signed_weighted_sq_sum_div_two
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) (c : ℝ)
    (hcv : ∀ k, c * weight k * (1 / 3 : ℝ) < 1) :
    Integrable (fun z ↦ Real.exp (c * ∑ k, weight k *
      initializationStandardizedOutputAmplitudeVector n r z k ^ 2 / 2))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  let Q : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ weight k * (X k z) ^ 2 / 2
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_iIndepFun n r
  have hXmeas (k : Fin n) : Measurable (X k) := by
    simpa [X, Function.comp_def, initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector] using
      (continuous_const_mul (Real.sqrt (n : ℝ))).measurable.comp
        (measurable_pi_apply (.outputAmplitude k : InitializationCoordinate n r))
  have hQ : iIndepFun Q μ :=
    hX.comp (fun k x ↦ weight k * x ^ 2 / 2) (fun _ ↦ by fun_prop)
  have hQmeas (k : Fin n) : Measurable (Q k) := by
    dsimp only [Q]
    exact measurable_const.mul ((hXmeas k).pow_const 2) |>.div_const 2
  have hcoordinate (k : Fin n) : Integrable (fun z ↦ Real.exp (c * Q k z)) μ := by
    have hlaw := initialization_standardizedOutputAmplitude_hasLaw n r hn k
    have hGaussianIntegral : Integrable
        (fun x : ℝ ↦ Real.exp (c * weight k * x ^ 2 / 2))
        (gaussianReal 0 (1 / 3 : NNReal)) :=
      integrable_exp_signed_mul_sq_div_two_gaussianReal_zero
        (c * weight k) (1 / 3 : NNReal) (by
          have h := hcv k
          norm_num at h ⊢
          exact h)
    rw [← hlaw.map_eq] at hGaussianIntegral
    have hcomp := (integrable_map_measure hGaussianIntegral.aestronglyMeasurable
      hlaw.aemeasurable).mp hGaussianIntegral
    change Integrable (fun z ↦ Real.exp (c * weight k * (X k z) ^ 2 / 2)) μ at hcomp
    apply hcomp.congr
    filter_upwards with z
    dsimp only [Q]
    congr 1
    ring
  have hsum := hQ.integrable_exp_mul_sum hQmeas (s := Finset.univ)
    (fun k _ ↦ hcoordinate k)
  change Integrable (fun z ↦ Real.exp (c * ∑ k, Q k z)) μ
  simpa only [Finset.sum_apply] using hsum

/-- Exact signed Chernoff bound for the centered weighted-square process.
The weights may have either sign; only the positive-Laplace domain is needed. -/
theorem initialization_standardizedOutputAmplitude_centered_signed_weighted_sq_measureReal_ge_chernoff
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ)
    (threshold c : ℝ) (hc : 0 ≤ c)
    (hcv : ∀ k, c * weight k * (1 / 3 : ℝ) < 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ ∑ k, weight k *
        (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)} ≤
      Real.exp (-(c * (threshold + (1 / 3 : ℝ) * ∑ k, weight k) / 2)) *
        ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    ∑ k, weight k * initializationStandardizedOutputAmplitudeVector n r z k ^ 2
  let s : ℝ := c / 2
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμprob
  have hs_nonneg : 0 ≤ s := by dsimp [s]; positivity
  have hkernel_integrable : Integrable (fun z ↦ Real.exp (s * energy z)) μ := by
    have h := initialization_standardizedOutputAmplitude_integrable_exp_signed_weighted_sq_sum_div_two
      n r hn weight c hcv
    convert h using 1
    funext z
    dsimp [s, energy]
    congr 1
    simp only [Finset.mul_sum]
    ring_nf
  have hmgf : mgf energy μ s =
      ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
    unfold mgf
    calc
      ∫ z, Real.exp (s * energy z) ∂μ =
          ∫ z, Real.exp (c * ∑ k, weight k *
            initializationStandardizedOutputAmplitudeVector n r z k ^ 2 / 2) ∂μ := by
              apply integral_congr_ae
              filter_upwards with z
              congr 1
              dsimp [s, energy]
              simp only [Finset.mul_sum]
              ring_nf
      _ = ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ :=
        initialization_standardizedOutputAmplitude_integral_exp_signed_weighted_sq_sum_div_two
          n r hn weight c hcv
  have hevent : {z | threshold ≤ ∑ k, weight k *
      (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)} =
      {z | threshold + (1 / 3 : ℝ) * ∑ k, weight k ≤ energy z} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    dsimp only [energy]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    constructor <;> intro h <;> nlinarith
  change μ.real _ ≤ _
  rw [hevent]
  calc
    μ.real {z | threshold + (1 / 3 : ℝ) * ∑ k, weight k ≤ energy z} ≤
        Real.exp (-s * (threshold + (1 / 3 : ℝ) * ∑ k, weight k)) *
          mgf energy μ s :=
      measure_ge_le_exp_mul_mgf _ hs_nonneg hkernel_integrable
    _ = Real.exp (-(c * (threshold + (1 / 3 : ℝ) * ∑ k, weight k) / 2)) *
        ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹ := by
          rw [hmgf]
          congr 2
          dsimp [s]
          ring

/-- A centered signed Gaussian square has a quadratic log-Laplace bound on
the symmetric half-domain. -/
theorem exp_neg_half_mul_sqrt_one_sub_inv_le_exp_sq
    {x : ℝ} (hhi : x ≤ 1 / 2) :
    Real.exp (-x / 2) * (Real.sqrt (1 - x))⁻¹ ≤ Real.exp (x ^ 2) := by
  have hbase : 0 < 1 - x := by linarith
  have hratio : (1 - x)⁻¹ - 1 - x ≤ 2 * x ^ 2 := by
    have hbasic : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp
      ring
    rw [hbasic]
    rw [sub_le_iff_le_add]
    apply (div_le_iff₀ hbase).mpr
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase)
  rw [Real.log_inv] at hlog
  have hlogbound : -Real.log (1 - x) - x ≤ 2 * x ^ 2 := by linarith
  have hunit : (Real.sqrt (1 - x))⁻¹ ≤ Real.exp (x / 2 + x ^ 2) := by
    apply (sq_le_sq₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)).mp
    calc
      ((Real.sqrt (1 - x))⁻¹) ^ 2 = (1 - x)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hbase.le]
      _ ≤ Real.exp (x + 2 * x ^ 2) := by
        apply (Real.log_le_iff_le_exp (inv_pos.mpr hbase)).mp
        rw [Real.log_inv]
        linarith
      _ = (Real.exp (x / 2 + x ^ 2)) ^ 2 := by
        symm
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  calc
    Real.exp (-x / 2) * (Real.sqrt (1 - x))⁻¹ ≤
        Real.exp (-x / 2) * Real.exp (x / 2 + x ^ 2) :=
      mul_le_mul_of_nonneg_left hunit (Real.exp_nonneg _)
    _ = Real.exp (x ^ 2) := by rw [← Real.exp_add]; congr 1; ring

/-- The centered signed Gaussian determinant product costs the sum of
squared spectral weights, with no ambient-dimension factor. -/
theorem prod_exp_neg_half_mul_sqrt_one_sub_inv_le_exp_sum_sq
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ k, x k ≤ 1 / 2) :
    (∏ k, Real.exp (-(x k) / 2) * (Real.sqrt (1 - x k))⁻¹) ≤
      Real.exp (∑ k, (x k) ^ 2) := by
  calc
    (∏ k, Real.exp (-(x k) / 2) * (Real.sqrt (1 - x k))⁻¹) ≤
        ∏ k, Real.exp ((x k) ^ 2) := by
          apply Finset.prod_le_prod
          · intro k _
            exact mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
          · intro k _
            exact exp_neg_half_mul_sqrt_one_sub_inv_le_exp_sq (hx k)
    _ = Real.exp (∑ k, (x k) ^ 2) := by rw [Real.exp_sum]

/-- A dimension-free sub-Gaussian Chernoff exponent for a centered signed
weighted-square process, valid up to its spectral half-domain. -/
theorem initialization_standardizedOutputAmplitude_centered_signed_weighted_sq_measureReal_ge_le_exp
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ)
    (threshold c : ℝ) (hc : 0 ≤ c)
    (hhalf : ∀ k, c * weight k / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ ∑ k, weight k *
        (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)} ≤
      Real.exp (-(c * threshold / 2) +
        (c ^ 2 / 9) * ∑ k, weight k ^ 2) := by
  let x : Fin n → ℝ := fun k ↦ c * weight k / 3
  have hx (k : Fin n) : x k ≤ 1 / 2 := hhalf k
  have hcv (k : Fin n) : c * weight k * (1 / 3 : ℝ) < 1 := by
    have h := hhalf k
    nlinarith
  have htail :=
    initialization_standardizedOutputAmplitude_centered_signed_weighted_sq_measureReal_ge_chernoff
      n r hn weight threshold c hc hcv
  have hfactor :
      Real.exp (-(c * (threshold + (1 / 3 : ℝ) * ∑ k, weight k) / 2)) *
        (∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹) =
      Real.exp (-(c * threshold / 2)) *
        ∏ k, Real.exp (-(x k) / 2) * (Real.sqrt (1 - x k))⁻¹ := by
    have hsum : (∑ k, -(x k) / 2) = -(c * ((1 / 3 : ℝ) * ∑ k, weight k) / 2) := by
      calc
        (∑ k, -(x k) / 2) = ∑ k, (-(c / 6)) * weight k := by
          apply Finset.sum_congr rfl
          intro k _
          dsimp only [x]
          ring
        _ = (-(c / 6)) * ∑ k, weight k := by rw [Finset.mul_sum]
        _ = -(c * ((1 / 3 : ℝ) * ∑ k, weight k) / 2) := by ring
    calc
      Real.exp (-(c * (threshold + (1 / 3 : ℝ) * ∑ k, weight k) / 2)) *
          (∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹) =
        Real.exp (-(c * threshold / 2)) *
          (Real.exp (-(c * ((1 / 3 : ℝ) * ∑ k, weight k) / 2)) *
            ∏ k, (Real.sqrt (1 - c * weight k * (1 / 3 : ℝ)))⁻¹) := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 1
            ring
      _ = Real.exp (-(c * threshold / 2)) *
          ((∏ k, Real.exp (-(x k) / 2)) *
            ∏ k, (Real.sqrt (1 - x k))⁻¹) := by
            rw [← Real.exp_sum, hsum]
            congr 2
            apply Finset.prod_congr rfl
            intro k _
            dsimp only [x]
            ring
      _ = Real.exp (-(c * threshold / 2)) *
          ∏ k, Real.exp (-(x k) / 2) * (Real.sqrt (1 - x k))⁻¹ := by
            rw [Finset.prod_mul_distrib]
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | threshold ≤ ∑ k, weight k *
          (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ k, Real.exp (-(x k) / 2) * (Real.sqrt (1 - x k))⁻¹ := by
          rw [← hfactor]
          exact htail
    _ ≤ Real.exp (-(c * threshold / 2)) * Real.exp (∑ k, (x k) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (prod_exp_neg_half_mul_sqrt_one_sub_inv_le_exp_sum_sq x hx)
        (Real.exp_nonneg _)
    _ = Real.exp (-(c * threshold / 2) +
        (c ^ 2 / 9) * ∑ k, weight k ^ 2) := by
          rw [← Real.exp_add]
          have hsq : (∑ k, (x k) ^ 2) =
              (c ^ 2 / 9) * ∑ k, weight k ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            dsimp only [x]
            ring
          rw [hsq]

/-- The matrix extracted from the literal quadratic score is Hermitian even
though it need not be positive semidefinite. -/
theorem sourceInitialHiddenQuadraticSymmetricPart_isHermitian
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (sourceInitialHiddenQuadraticSymmetricPart C).IsHermitian := by
  unfold sourceInitialHiddenQuadraticSymmetricPart
  apply Matrix.IsHermitian.smul
  · have hstar : C.conjTranspose = C.transpose := by
      ext i j
      simp [Matrix.conjTranspose]
    rw [← hstar]
    exact Matrix.isHermitian_add_transpose_self C
  · exact isSelfAdjoint_iff.mpr rfl

end

end MMNNTrain
