import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightProjectedEnergyChiSquare
import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Fixed-direction truncated outer-row fourth-power tail

This is a fixed deterministic direction statement. The projection truncation
keeps the independent summands bounded; no conditioning on a joint row event
is used. A later net argument may union these tails before removing truncation.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The fourth moment of a centered real Gaussian is three times the square
of its variance. -/
theorem gaussianReal_zero_integral_pow_four (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  calc
    ∫ x, x ^ 4 ∂gaussianReal 0 v =
        iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 v)) 0 := by
          rw [iteratedDeriv_mgf_zero] <;> simp
    _ = 3 * (v : ℝ) ^ 2 := by
      have hmgf : mgf (fun x : ℝ ↦ x) (gaussianReal 0 v) =
          fun t ↦ Real.exp ((v : ℝ) * t ^ 2 / 2) := by
        rw [mgf_fun_id_gaussianReal]
        ext t
        ring
      have hfirst : deriv (fun t : ℝ ↦ Real.exp ((v : ℝ) * t ^ 2 / 2)) =
          fun t ↦ (v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
        ext t
        rw [_root_.deriv_exp (by fun_prop)]
        simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
          Nat.cast_ofNat, DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul,
          deriv_fun_pow, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
        ring
      have hsecond : deriv (fun t : ℝ ↦ (v : ℝ) * t *
          Real.exp ((v : ℝ) * t ^ 2 / 2)) =
          fun t ↦ ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) *
            Real.exp ((v : ℝ) * t ^ 2 / 2) := by
        ext t
        rw [deriv_fun_mul (by fun_prop) (by fun_prop), hfirst]
        rw [deriv_const_mul_id]
        ring
      have hthird : deriv (fun t : ℝ ↦ ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) *
          Real.exp ((v : ℝ) * t ^ 2 / 2)) =
          fun t ↦ (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) *
            Real.exp ((v : ℝ) * t ^ 2 / 2) := by
        ext t
        rw [deriv_fun_mul (by fun_prop) (by fun_prop), hfirst]
        rw [deriv_fun_add (by fun_prop) (by fun_prop)]
        simp only [deriv_const', deriv_const_mul_field, zero_add]
        rw [deriv_pow_field]
        ring
      have hfourth : deriv (fun t : ℝ ↦
          (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) *
            Real.exp ((v : ℝ) * t ^ 2 / 2)) =
          fun t ↦ (3 * (v : ℝ) ^ 2 + 6 * (v : ℝ) ^ 3 * t ^ 2 +
            (v : ℝ) ^ 4 * t ^ 4) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
        ext t
        rw [deriv_fun_mul (by fun_prop) (by fun_prop), hfirst]
        rw [deriv_fun_add (by fun_prop) (by fun_prop)]
        simp only [deriv_const_mul_field]
        rw [deriv_const_mul_id, deriv_pow_field]
        ring
      rw [hmgf, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_succ, iteratedDeriv_zero, hfirst, hsecond, hthird, hfourth]
      norm_num

/-- A fourth-power projection truncated at scalar threshold `T`. -/
def outerRowTruncatedFourth (T x : ℝ) : ℝ :=
  if |x| ≤ T then x ^ 4 else 0

private theorem measurable_outerRowTruncatedFourth (T : ℝ) :
    Measurable (outerRowTruncatedFourth T) := by
  unfold outerRowTruncatedFourth
  exact Measurable.ite
    (measurableSet_le (by fun_prop : Measurable (fun x : ℝ ↦ |x|)) measurable_const)
    (measurable_id.pow_const 4) measurable_const

private theorem outerRowTruncatedFourth_mem_Icc {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    outerRowTruncatedFourth T x ∈ Set.Icc 0 (T ^ 4) := by
  unfold outerRowTruncatedFourth
  split_ifs with h
  · constructor
    · positivity
    · have hpow := pow_le_pow_left₀ (abs_nonneg x) h 4
      have hrewrite : |x| ^ 4 = x ^ 4 := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
        · rw [abs_of_nonpos hx]
          ring
      simpa only [hrewrite] using hpow
  · constructor
    · exact le_refl _
    · positivity

/-- The initialized projection has the exact scalar Gaussian fourth moment. -/
theorem initializationOuterWeightProjectedRowVector_integral_pow_four
    (n r : ℕ) (hr : r ≠ 0) (w : Fin r → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) (k : Fin n) :
    ∫ z, initializationOuterWeightProjectedRowVector n r w z k ^ 4
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      3 * (outerWeightVariance r : ℝ) ^ 2 := by
  let hlaw := initializationOuterWeightProjectedRowVector_coordinate_hasLaw
    n r hr w hw k
  calc
    ∫ z, initializationOuterWeightProjectedRowVector n r w z k ^ 4
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) =
        ∫ x, x ^ 4 ∂gaussianReal 0 (outerWeightVariance r) := by
          simpa only [Function.comp_apply] using
            hlaw.integral_comp (by fun_prop :
              AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4)
                (gaussianReal 0 (outerWeightVariance r)))
    _ = _ := gaussianReal_zero_integral_pow_four _

/-- Truncation does not increase the fourth moment of a fixed initialized
outer-row projection. -/
theorem initializationOuterWeightProjectedRowVector_integral_truncatedFourth_le
    (n r : ℕ) (hr : r ≠ 0) (w : Fin r → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) (k : Fin n) (T : ℝ) (hT : 0 ≤ T) :
    ∫ z, outerRowTruncatedFourth T
      (initializationOuterWeightProjectedRowVector n r w z k)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) ≤
      3 * (outerWeightVariance r : ℝ) ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ initializationOuterWeightProjectedRowVector n r w z k
  have hX : Measurable X :=
    (measurable_outerWeightRowLinearFunctional r w).comp
      (measurable_initializationOuterWeightRowVector n r k)
  have htrunc : Integrable (fun z ↦ outerRowTruncatedFourth T (X z)) μ := by
    apply Integrable.of_bound ((measurable_outerRowTruncatedFourth T).comp hX).aestronglyMeasurable
      (T ^ 4)
    filter_upwards with z
    change ‖outerRowTruncatedFourth T (X z)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (outerRowTruncatedFourth_mem_Icc hT (X z)).1]
    exact (outerRowTruncatedFourth_mem_Icc hT (X z)).2
  have hfour : Integrable (fun z ↦ X z ^ 4) μ := by
    have hLaw := initializationOuterWeightProjectedRowVector_coordinate_hasLaw
      n r hr w hw k
    have hmem : MemLp X 4 μ := hLaw.hasGaussianLaw.memLp (by norm_num)
    have hEven : Even 4 := ⟨2, by norm_num⟩
    simpa only [Real.norm_eq_abs, hEven.pow_abs] using
      hmem.integrable_norm_pow (show (4 : ℕ) ≠ 0 by norm_num)
  have hpoint (z : InitializationCoordinate n r → ℝ) :
      outerRowTruncatedFourth T (X z) ≤ X z ^ 4 := by
    unfold outerRowTruncatedFourth
    split_ifs
    · exact le_refl _
    · positivity
  calc
    ∫ z, outerRowTruncatedFourth T (X z) ∂μ ≤ ∫ z, X z ^ 4 ∂μ :=
      integral_mono htrunc hfour hpoint
    _ = 3 * (outerWeightVariance r : ℝ) ^ 2 :=
      initializationOuterWeightProjectedRowVector_integral_pow_four n r hr w hw k

/-- Independent bounded truncations obey a fixed-direction Hoeffding tail.
The untruncated Gaussian law is used only to bound the centering integrals. -/
theorem initializationOuterWeightProjectedRowVector_truncatedFourth_tail
    (n r : ℕ) (hr : r ≠ 0) (w : Fin r → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε ≤
        ∑ k, outerRowTruncatedFourth T
          (initializationOuterWeightProjectedRowVector n r w z k)} ≤
      Real.exp (-ε ^ 2 /
        (2 * (n : ℝ) * (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ outerRowTruncatedFourth T
      (initializationOuterWeightProjectedRowVector n r w z k)
  have hIndep : iIndepFun X μ :=
    (initializationOuterWeightProjectedRowVector_iIndepFun n r w).comp
      (fun _ x ↦ outerRowTruncatedFourth T x)
      (fun _ ↦ measurable_outerRowTruncatedFourth T)
  have hMeas (k : Fin n) : AEMeasurable (X k) μ := by
    exact ((measurable_outerRowTruncatedFourth T).comp
      ((measurable_outerWeightRowLinearFunctional r w).comp
        (measurable_initializationOuterWeightRowVector n r k))).aemeasurable
  have hBound (k : Fin n) : ∀ᵐ z ∂μ, X k z ∈ Set.Icc 0 (T ^ 4) :=
    Filter.Eventually.of_forall fun z ↦ outerRowTruncatedFourth_mem_Icc hT _
  have hCenter := measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
    μ X hIndep (s := Finset.univ) hMeas hBound hε
  have hMean (k : Fin n) : μ[X k] ≤ 3 * (outerWeightVariance r : ℝ) ^ 2 :=
    initializationOuterWeightProjectedRowVector_integral_truncatedFourth_le
      n r hr w hw k T hT
  have hMeanSum : (∑ k : Fin n, μ[X k]) ≤
      (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ _k : Fin n, 3 * (outerWeightVariance r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hMean k
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsubset :
      {z | (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε ≤ ∑ k, X k z} ⊆
      {z | ε ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)), (X k z - μ[X k])} := by
    intro z hz
    change ε ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)), (X k z - μ[X k])
    change (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε ≤
      ∑ k, X k z at hz
    simp only [Finset.sum_sub_distrib]
    linarith
  calc
    μ.real {z | (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε ≤
      ∑ k, X k z} ≤
        μ.real {z | ε ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)),
          (X k z - μ[X k])} := measureReal_mono hsubset
    _ ≤ Real.exp (-ε ^ 2 /
        (2 * (↑(∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 (T ^ 4)) : ℝ))) := hCenter
    _ = Real.exp (-ε ^ 2 /
        (2 * (n : ℝ) * (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_fin]
          push_cast
          ring

#print axioms initializationOuterWeightProjectedRowVector_truncatedFourth_tail

end

end MMNNTrain
