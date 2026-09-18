import MMNNTrain.InitializationUniformSineFeatureTensorProduct
import Mathlib.MeasureTheory.Integral.Prod

/-!
Fubini factorization of finite sine-tensor moments.

Combined with the preceding finite-product identity, this turns each power of
the sine-feature inner product into the square of a one-source tensor moment.
The result is deliberately stated for a bounded measurable density so the
literal radial-weighted target density can be substituted without additional
analytic assumptions.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- The product initialization law for an `m`-tuple of sine features. -/
def uniformSineFeatureTensorMeasure (m : ℕ) : Measure (Fin m → Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure))

/-- The `m`-fold sine-tensor moment of a bounded source density. -/
def uniformSineFeatureTensorMoment
    (h : ℝ → ℝ) (m : ℕ) (u : Fin m → Fin 2 → ℝ) : ℝ :=
  ∫ x, h x * uniformSineFeatureTensorProduct m u x ∂normalizedIntervalMeasure

/-- The two-source tensor integral factors exactly into the square of the
corresponding one-source tensor moment. -/
theorem integral_uniformSineFeatureTensorProduct_factorizes
    (h : ℝ → ℝ) (m : ℕ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B) :
    (∫ p : ℝ × ℝ,
      (∫ u, uniformSineFeatureTensorProduct m u p.1 *
          uniformSineFeatureTensorProduct m u p.2 ∂uniformSineFeatureTensorMeasure m) *
        h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) =
      ∫ u, uniformSineFeatureTensorMoment h m u ^ 2 ∂uniformSineFeatureTensorMeasure m := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let μ : Measure (Fin m → Fin 2 → ℝ) := uniformSineFeatureTensorMeasure m
  let F : (ℝ × ℝ) → (Fin m → Fin 2 → ℝ) → ℝ := fun p u ↦
    (h p.1 * uniformSineFeatureTensorProduct m u p.1) *
      (h p.2 * uniformSineFeatureTensorProduct m u p.2)
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ, uniformSineFeatureTensorMeasure]
    infer_instance
  have hleftArg : Measurable (fun q : (ℝ × ℝ) × (Fin m → Fin 2 → ℝ) ↦ (q.2, q.1.1)) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hrightArg : Measurable (fun q : (ℝ × ℝ) × (Fin m → Fin 2 → ℝ) ↦ (q.2, q.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have htensorLeft : Measurable (fun q : (ℝ × ℝ) × (Fin m → Fin 2 → ℝ) ↦
      uniformSineFeatureTensorProduct m q.2 q.1.1) :=
    (continuous_uniformSineFeatureTensorProduct m).measurable.comp hleftArg
  have htensorRight : Measurable (fun q : (ℝ × ℝ) × (Fin m → Fin 2 → ℝ) ↦
      uniformSineFeatureTensorProduct m q.2 q.1.2) :=
    (continuous_uniformSineFeatureTensorProduct m).measurable.comp hrightArg
  have hFmeas : Measurable F.uncurry := by
    dsimp only [F]
    exact
      ((hh.comp (measurable_fst.comp measurable_fst)).mul htensorLeft).mul
        ((hh.comp (measurable_snd.comp measurable_fst)).mul htensorRight)
  have hside (u : Fin m → Fin 2 → ℝ) (x : ℝ) :
      |h x * uniformSineFeatureTensorProduct m u x| ≤ B := by
    rw [abs_mul]
    calc
      |h x| * |uniformSineFeatureTensorProduct m u x| ≤ B * 1 :=
        mul_le_mul (hbound x) (abs_uniformSineFeatureTensorProduct_le_one m u x)
          (abs_nonneg _) hB
      _ = B := by ring
  have hFint : Integrable F.uncurry (ν.prod ν |>.prod μ) := by
    refine Integrable.of_bound hFmeas.aestronglyMeasurable (B ^ 2) ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, F, abs_mul]
    calc
      |h q.1.1 * uniformSineFeatureTensorProduct m q.2 q.1.1| *
          |h q.1.2 * uniformSineFeatureTensorProduct m q.2 q.1.2| ≤ B * B :=
        mul_le_mul (hside q.2 q.1.1) (hside q.2 q.1.2) (abs_nonneg _) hB
      _ = B ^ 2 := by ring
  calc
    (∫ p : ℝ × ℝ,
      (∫ u, uniformSineFeatureTensorProduct m u p.1 *
          uniformSineFeatureTensorProduct m u p.2 ∂uniformSineFeatureTensorMeasure m) *
        h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) =
        ∫ p, ∫ u, F p u ∂μ ∂ν.prod ν := by
          apply integral_congr_ae
          filter_upwards with p
          have hfactor :
              (∫ u, F p u ∂μ) =
                (∫ u, uniformSineFeatureTensorProduct m u p.1 *
                  uniformSineFeatureTensorProduct m u p.2 ∂μ) * h p.1 * h p.2 := by
            calc
              (∫ u, F p u ∂μ) = ∫ u,
                  (h p.1 * h p.2) *
                    (uniformSineFeatureTensorProduct m u p.1 *
                      uniformSineFeatureTensorProduct m u p.2) ∂μ := by
                        apply integral_congr_ae
                        filter_upwards with u
                        dsimp only [F]
                        ring
              _ = (h p.1 * h p.2) *
                    ∫ u, uniformSineFeatureTensorProduct m u p.1 *
                      uniformSineFeatureTensorProduct m u p.2 ∂μ := by
                        rw [integral_const_mul]
              _ = (∫ u, uniformSineFeatureTensorProduct m u p.1 *
                    uniformSineFeatureTensorProduct m u p.2 ∂μ) * h p.1 * h p.2 := by
                      ring
          simpa only [ν, μ, uniformSineFeatureTensorMeasure] using hfactor.symm
    _ = ∫ u, ∫ p, F p u ∂ν.prod ν ∂μ := integral_integral_swap hFint
    _ = ∫ u, uniformSineFeatureTensorMoment h m u ^ 2 ∂uniformSineFeatureTensorMeasure m := by
      apply integral_congr_ae
      filter_upwards with u
      have hfactor :
          (∫ p, F p u ∂ν.prod ν) = uniformSineFeatureTensorMoment h m u ^ 2 := by
        change (∫ p : ℝ × ℝ,
          (h p.1 * uniformSineFeatureTensorProduct m u p.1) *
            (h p.2 * uniformSineFeatureTensorProduct m u p.2) ∂ν.prod ν) =
          (∫ x, h x * uniformSineFeatureTensorProduct m u x ∂ν) ^ 2
        rw [integral_prod_mul]
        ring
      simpa only [F, ν, μ, uniformSineFeatureTensorMeasure, uniformSineFeatureTensorMoment]
        using hfactor

/-- Each integrated exponential-series coefficient is a positive factorial
weight times the squared norm of the corresponding tensor moment. -/
theorem integral_uniformSineFeatureExponentialTerm_mul_eq_tensorMoment_sq
    (h : ℝ → ℝ) (m : ℕ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B) :
    (∫ p : ℝ × ℝ,
      uniformSineFeatureExponentialTerm m p.1 p.2 * h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) =
      ((1 / 9 : ℝ) ^ m / m!) *
        ∫ u, uniformSineFeatureTensorMoment h m u ^ 2 ∂uniformSineFeatureTensorMeasure m := by
  calc
    (∫ p : ℝ × ℝ,
      uniformSineFeatureExponentialTerm m p.1 p.2 * h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) =
        ∫ p : ℝ × ℝ,
          ((1 / 9 : ℝ) ^ m / m!) *
            (uniformSineFeatureInner p.1 p.2 ^ m * h p.1 * h p.2)
          ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
            apply integral_congr_ae
            filter_upwards with p
            unfold uniformSineFeatureExponentialTerm
            rw [div_pow]
            ring
    _ = ((1 / 9 : ℝ) ^ m / m!) *
          ∫ p : ℝ × ℝ, uniformSineFeatureInner p.1 p.2 ^ m * h p.1 * h p.2
          ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
            rw [integral_const_mul]
    _ = ((1 / 9 : ℝ) ^ m / m!) *
          ∫ p : ℝ × ℝ,
            (∫ u, uniformSineFeatureTensorProduct m u p.1 *
              uniformSineFeatureTensorProduct m u p.2 ∂uniformSineFeatureTensorMeasure m) *
              h p.1 * h p.2
            ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
              congr 1
              apply integral_congr_ae
              filter_upwards with p
              rw [uniformSineFeatureInner_pow_eq_integral_tensorProduct]
    _ = ((1 / 9 : ℝ) ^ m / m!) *
          ∫ u, uniformSineFeatureTensorMoment h m u ^ 2
            ∂uniformSineFeatureTensorMeasure m := by
              rw [integral_uniformSineFeatureTensorProduct_factorizes h m hh hB hbound]

/-- The bounded density quadratic form is the convergent sum of its
integrated exponential coefficients. -/
theorem hasSum_integral_uniformSineFeatureExponentialTerm_mul
    (h : ℝ → ℝ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B) :
    HasSum (fun m ↦ ∫ p : ℝ × ℝ,
      uniformSineFeatureExponentialTerm m p.1 p.2 * h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure))
      (∫ p : ℝ × ℝ,
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) * h p.1 * h p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let g : ℝ × ℝ → ℝ := fun p ↦ h p.1 * h p.2
  let F : ℕ → ℝ × ℝ → ℝ := fun m p ↦ uniformSineFeatureExponentialTerm m p.1 p.2 * g p
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hg : Measurable g := (hh.comp measurable_fst).mul (hh.comp measurable_snd)
  have hG (p : ℝ × ℝ) : |g p| ≤ B ^ 2 := by
    dsimp only [g]
    rw [abs_mul]
    calc
      |h p.1| * |h p.2| ≤ B * B := mul_le_mul (hbound p.1) (hbound p.2) (abs_nonneg _) hB
      _ = B ^ 2 := by ring
  have hFmeas (m : ℕ) : AEStronglyMeasurable (F m) (ν.prod ν) := by
    exact ((continuous_uniformSineFeatureExponentialTerm m).measurable.mul hg).aestronglyMeasurable
  have hFbound (m : ℕ) : ∀ᵐ p ∂ν.prod ν, ‖F m p‖ ≤ B ^ 2 * (1 / 9 : ℝ) ^ m / m! := by
    filter_upwards with p
    have hterm := norm_uniformSineFeatureExponentialTerm_le m p.1 p.2
    have hgnorm : ‖g p‖ ≤ B ^ 2 := by
      simpa only [Real.norm_eq_abs] using hG p
    calc
      ‖F m p‖ = ‖uniformSineFeatureExponentialTerm m p.1 p.2‖ * ‖g p‖ := by
        rw [F, norm_mul]
      _ ≤ ((1 / 9 : ℝ) ^ m / m!) * B ^ 2 :=
        mul_le_mul hterm hgnorm (norm_nonneg _) (by positivity)
      _ = B ^ 2 * (1 / 9 : ℝ) ^ m / m! := by ring
  have hsummable : ∀ᵐ p ∂ν.prod ν, Summable fun m ↦ B ^ 2 * (1 / 9 : ℝ) ^ m / m! := by
    filter_upwards with p
    exact (Real.summable_pow_div_factorial (1 / 9 : ℝ)).mul_left (B ^ 2)
  have hintegrable : Integrable (fun _ : ℝ × ℝ ↦
      ∑' m, B ^ 2 * (1 / 9 : ℝ) ^ m / m!) (ν.prod ν) := by
    exact integrable_const _
  have hsum := hasSum_integral_of_dominated_convergence
    (μ := ν.prod ν) (fun m _ ↦ B ^ 2 * (1 / 9 : ℝ) ^ m / m!) hFmeas hFbound hsummable
      hintegrable (by
        filter_upwards with p
        exact (uniformSineFeatureExponentialTerm_hasSum p.1 p.2).mul_right (g p))
  simpa only [F, g, ν] using hsum

/-- Every bounded-density integrated exponential coefficient is nonnegative. -/
theorem integral_uniformSineFeatureExponentialTerm_mul_nonneg
    (h : ℝ → ℝ) (m : ℕ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B) :
    0 ≤ ∫ p : ℝ × ℝ,
      uniformSineFeatureExponentialTerm m p.1 p.2 * h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  rw [integral_uniformSineFeatureExponentialTerm_mul_eq_tensorMoment_sq h m hh hB hbound]
  exact mul_nonneg (by positivity) (integral_nonneg fun u ↦ sq_nonneg _)

/-- A bounded measurable density has integrable finite sine-tensor moments
as functions of the feature tuple. -/
theorem integrable_uniformSineFeatureTensorMoment
    (h : ℝ → ℝ) (m : ℕ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B) :
    Integrable (uniformSineFeatureTensorMoment h m) (uniformSineFeatureTensorMeasure m) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let μ : Measure (Fin m → Fin 2 → ℝ) := uniformSineFeatureTensorMeasure m
  let G : (Fin m → Fin 2 → ℝ) × ℝ → ℝ := fun q ↦
    h q.2 * uniformSineFeatureTensorProduct m q.1 q.2
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ, uniformSineFeatureTensorMeasure]
    infer_instance
  have hGmeas : Measurable G := by
    dsimp only [G]
    exact (hh.comp measurable_snd).mul (continuous_uniformSineFeatureTensorProduct m).measurable
  have hGint : Integrable G (μ.prod ν) := by
    refine Integrable.of_bound hGmeas.aestronglyMeasurable B ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, G, abs_mul]
    calc
      |h q.2| * |uniformSineFeatureTensorProduct m q.1 q.2| ≤ B * 1 :=
        mul_le_mul (hbound q.2) (abs_uniformSineFeatureTensorProduct_le_one m q.1 q.2)
          (abs_nonneg _) hB
      _ = B := by ring
  simpa only [ν, μ, G, uniformSineFeatureTensorMeasure, uniformSineFeatureTensorMoment] using
    hGint.integral_prod_left

/-- The squared finite sine-tensor moment is integrable under the same
boundedness assumptions. -/
theorem integrable_uniformSineFeatureTensorMoment_sq
    (h : ℝ → ℝ) (m : ℕ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B) :
    Integrable (fun u ↦ uniformSineFeatureTensorMoment h m u ^ 2)
      (uniformSineFeatureTensorMeasure m) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let μ : Measure (Fin m → Fin 2 → ℝ) := uniformSineFeatureTensorMeasure m
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : IsProbabilityMeasure ν := IsProbabilityMeasure.mk (by
    dsimp only [ν]
    exact normalizedIntervalMeasure_univ)
  have hmoment : Integrable (uniformSineFeatureTensorMoment h m) μ := by
    simpa only [μ] using integrable_uniformSineFeatureTensorMoment h m hh hB hbound
  have hmoment_bound (u : Fin m → Fin 2 → ℝ) :
      ‖uniformSineFeatureTensorMoment h m u‖ ≤ B := by
    change ‖∫ x, h x * uniformSineFeatureTensorProduct m u x ∂ν‖ ≤ B
    calc
      ‖∫ x, h x * uniformSineFeatureTensorProduct m u x ∂ν‖ ≤ B * ν.real Set.univ :=
        norm_integral_le_of_norm_le_const (by
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hbound x) (abs_uniformSineFeatureTensorProduct_le_one m u x)
            (abs_nonneg _) hB)
      _ = B := by simp
  refine Integrable.of_bound hmoment.aestronglyMeasurable (B ^ 2) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    uniformSineFeatureTensorMoment h m u ^ 2 = |uniformSineFeatureTensorMoment h m u| ^ 2 :=
      (sq_abs _).symm
    _ ≤ B ^ 2 := (sq_le_sq₀ (abs_nonneg _) hB).mpr (by
      simpa only [Real.norm_eq_abs] using hmoment_bound u)

/-- If the bounded-density exponential kernel form vanishes, then every one
of its nonnegative integrated power-series coefficients vanishes. -/
theorem integral_uniformSineFeatureExponentialTerm_mul_eq_zero_of_expQuadratic_eq_zero
    (h : ℝ → ℝ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B)
    (hzero : ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) * h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) = 0)
    (m : ℕ) :
    (∫ p : ℝ × ℝ,
      uniformSineFeatureExponentialTerm m p.1 p.2 * h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) = 0 := by
  let c : ℕ → ℝ := fun k ↦ ∫ p : ℝ × ℝ,
    uniformSineFeatureExponentialTerm k p.1 p.2 * h p.1 * h p.2
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)
  have hsum := hasSum_integral_uniformSineFeatureExponentialTerm_mul h hh hB hbound
  have htsum : ∑' k, c k = 0 := by
    calc
      ∑' k, c k = ∫ p : ℝ × ℝ,
          Real.exp (uniformSineFeatureInner p.1 p.2 / 9) * h p.1 * h p.2
          ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
            simpa only [c] using hsum.tsum_eq
      _ = 0 := hzero
  have hnonneg (k : ℕ) : 0 ≤ c k := by
    dsimp only [c]
    exact integral_uniformSineFeatureExponentialTerm_mul_nonneg h k hh hB hbound
  change c m = 0
  by_contra hne
  have hpos : 0 < c m := lt_of_le_of_ne (hnonneg m) (Ne.symm hne)
  have htotal_pos : 0 < ∑' k, c k := hsum.summable.tsum_pos hnonneg m hpos
  rw [htsum] at htotal_pos
  norm_num at htotal_pos

/-- Consequently, every finite sine-tensor moment has zero squared integral
when the bounded-density exponential kernel form vanishes. -/
theorem integral_uniformSineFeatureTensorMoment_sq_eq_zero_of_expQuadratic_eq_zero
    (h : ℝ → ℝ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B)
    (hzero : ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) * h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) = 0)
    (m : ℕ) :
    (∫ u, uniformSineFeatureTensorMoment h m u ^ 2
      ∂uniformSineFeatureTensorMeasure m) = 0 := by
  have hcoefficient :=
    integral_uniformSineFeatureExponentialTerm_mul_eq_zero_of_expQuadratic_eq_zero
      h hh hB hbound hzero m
  rw [integral_uniformSineFeatureExponentialTerm_mul_eq_tensorMoment_sq h m hh hB hbound]
    at hcoefficient
  exact (mul_eq_zero.mp hcoefficient).resolve_left (by positivity)

/-- Vanishing of the exponential kernel form gives almost-everywhere
vanishing of every finite sine-tensor moment. -/
theorem ae_eq_zero_uniformSineFeatureTensorMoment_of_expQuadratic_eq_zero
    (h : ℝ → ℝ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B)
    (hzero : ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) * h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) = 0)
    (m : ℕ) :
    uniformSineFeatureTensorMoment h m =ᵐ[uniformSineFeatureTensorMeasure m] 0 := by
  have hsqint := integrable_uniformSineFeatureTensorMoment_sq h m hh hB hbound
  have hsqzero :=
    integral_uniformSineFeatureTensorMoment_sq_eq_zero_of_expQuadratic_eq_zero
      h hh hB hbound hzero m
  have hsq_ae : (fun u ↦ uniformSineFeatureTensorMoment h m u ^ 2) =ᵐ[
      uniformSineFeatureTensorMeasure m] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u ↦ sq_nonneg _) hsqint).mp hsqzero
  filter_upwards [hsq_ae] with u hu
  exact sq_eq_zero_iff.mp hu

end

end MMNNTrain
