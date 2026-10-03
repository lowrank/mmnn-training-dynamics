import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeStandardization
import Mathlib.Probability.Moments.MGFAnalytic

/-!
Exact fourth moments for the standardized output-amplitude block.

The frozen weighted covariance is quadratic in the standardized amplitudes.
Its second-moment concentration therefore needs the fourth scalar Gaussian
moment, not merely the variance.  This module derives that moment directly
from the real Gaussian MGF, so later covariance arguments need not introduce
an extra probabilistic interface.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The second scalar moment of a standardized output-amplitude coordinate is
exactly the variance `1 / 3`. -/
theorem initialization_standardizedOutputAmplitude_integral_sq
    (n r : ℕ) (hn : n ≠ 0) (k : Fin n) :
    ∫ z, initializationStandardizedOutputAmplitudeVector n r z k ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = (1 / 3 : ℝ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  have hmean : ∫ z, X z ∂μ = 0 := by
    rw [(initialization_standardizedOutputAmplitude_hasLaw n r hn k).integral_eq]
    simp
  have hvariance : Var[X; μ] = ∫ z, X z ^ 2 ∂μ :=
    variance_of_integral_eq_zero
      (initialization_standardizedOutputAmplitude_hasLaw n r hn k).aemeasurable hmean
  calc
    ∫ z, X z ^ 2 ∂μ = Var[X; μ] := hvariance.symm
    _ = (1 / 3 : ℝ) := by
      rw [(initialization_standardizedOutputAmplitude_hasLaw n r hn k).variance_eq,
        variance_id_gaussianReal]
      norm_num

/-- The fourth scalar moment of a standardized output-amplitude coordinate is
`3 (1 / 3)^2 = 1 / 3`.  The calculation is kept explicit because this is the
diagonal term in the forthcoming centered covariance second moment. -/
theorem initialization_standardizedOutputAmplitude_integral_pow_four
    (n r : ℕ) (hn : n ≠ 0) (k : Fin n) :
    ∫ z, initializationStandardizedOutputAmplitudeVector n r z k ^ 4
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = (1 / 3 : ℝ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  have hX : HasLaw X (gaussianReal 0 (1 / 3 : ℝ≥0)) μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_hasLaw n r hn k
  have hpower_meas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4)
      (gaussianReal 0 (1 / 3 : ℝ≥0)) := by
    fun_prop
  calc
    ∫ z, X z ^ 4 ∂μ = ∫ x, x ^ 4 ∂gaussianReal 0 (1 / 3 : ℝ≥0) := by
      simpa only [Function.comp_apply] using hX.integral_comp hpower_meas
    _ = iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 (1 / 3 : ℝ≥0))) 0 := by
      rw [iteratedDeriv_mgf_zero] <;> simp
    _ = (1 / 3 : ℝ) := by
      have hmgf : mgf (fun x : ℝ ↦ x) (gaussianReal 0 (1 / 3 : ℝ≥0)) =
          fun t ↦ Real.exp (t ^ 2 / 6) := by
        rw [mgf_fun_id_gaussianReal]
        ext t
        norm_num
        ring
      have hfirst : deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 6)) =
          fun t ↦ (t / 3) * Real.exp (t ^ 2 / 6) := by
        ext t
        rw [_root_.deriv_exp (by fun_prop)]
        simp only [deriv_div_const, differentiableAt_fun_id, Nat.cast_ofNat, deriv_fun_pow,
          Nat.add_one_sub_one, pow_one,
          deriv_id'', mul_one]
        ring
      have hsecond : deriv (fun t : ℝ ↦ (t / 3) * Real.exp (t ^ 2 / 6)) =
          fun t ↦ (1 / 3 + t ^ 2 / 9) * Real.exp (t ^ 2 / 6) := by
        ext t
        rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_div_const, deriv_id'', hfirst]
        ring
      have hthird : deriv (fun t : ℝ ↦ (1 / 3 + t ^ 2 / 9) * Real.exp (t ^ 2 / 6)) =
          fun t ↦ (t / 3 + t ^ 3 / 27) * Real.exp (t ^ 2 / 6) := by
        ext t
        rw [deriv_fun_mul (by fun_prop) (by fun_prop),
          deriv_fun_add (by fun_prop) (by fun_prop)]
        simp only [deriv_const', deriv_div_const, differentiableAt_fun_id, deriv_fun_pow,
          Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one]
        rw [hfirst]
        ring
      have hfourth : deriv (fun t : ℝ ↦ (t / 3 + t ^ 3 / 27) * Real.exp (t ^ 2 / 6)) =
          fun t ↦ (1 / 3 + 2 * t ^ 2 / 9 + t ^ 4 / 81) * Real.exp (t ^ 2 / 6) := by
        ext t
        rw [deriv_fun_mul (by fun_prop) (by fun_prop),
          deriv_fun_add (by fun_prop) (by fun_prop)]
        simp only [deriv_div_const, differentiableAt_fun_id, deriv_fun_pow,
          Nat.cast_ofNat, Nat.add_one_sub_one, deriv_id'', mul_one]
        rw [hfirst]
        ring
      rw [hmgf, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_succ, iteratedDeriv_zero, hfirst, hsecond, hthird, hfourth]
      norm_num

/-- Centering the standardized amplitude square leaves the exact variance
`2 / 9`.  This is the diagonal cancellation term for the frozen covariance
second-moment calculation. -/
theorem initialization_standardizedOutputAmplitude_integral_centered_sq_sq
    (n r : ℕ) (hn : n ≠ 0) (k : Fin n) :
    ∫ z, (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3) ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = (2 / 9 : ℝ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  have hμ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμ
  have hX : HasLaw X (gaussianReal 0 (1 / 3 : ℝ≥0)) μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_hasLaw n r hn k
  have hXsq : Integrable (fun z ↦ X z ^ 2) μ :=
    hX.hasGaussianLaw.memLp_two.integrable_sq
  have hXfour : Integrable (fun z ↦ X z ^ 4) μ := by
    have hmem : MemLp X 4 μ := hX.hasGaussianLaw.memLp (by norm_num)
    have hEven : Even 4 := ⟨2, by norm_num⟩
    simpa only [Real.norm_eq_abs, hEven.pow_abs] using
      hmem.integrable_norm_pow (show (4 : ℕ) ≠ 0 by norm_num)
  have hrewrite (z : InitializationCoordinate n r → ℝ) :
      (X z ^ 2 - 1 / 3) ^ 2 = X z ^ 4 - (2 / 3 : ℝ) * X z ^ 2 + 1 / 9 := by
    ring
  calc
    ∫ z, (X z ^ 2 - 1 / 3) ^ 2 ∂μ =
        ∫ z, X z ^ 4 - (2 / 3 : ℝ) * X z ^ 2 + 1 / 9 ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          exact hrewrite z
    _ = (∫ z, X z ^ 4 ∂μ) - (2 / 3 : ℝ) * (∫ z, X z ^ 2 ∂μ) + 1 / 9 := by
      rw [integral_add (f := fun z ↦ X z ^ 4 - (2 / 3 : ℝ) * X z ^ 2)
        (g := fun _ ↦ (1 / 9 : ℝ)) (hXfour.sub (hXsq.const_mul _)) (integrable_const _),
        integral_sub hXfour (hXsq.const_mul _), integral_const_mul, integral_const]
      simp
    _ = (2 / 9 : ℝ) := by
      rw [show (∫ z, X z ^ 4 ∂μ) = (1 / 3 : ℝ) by
        simpa only [X, μ] using initialization_standardizedOutputAmplitude_integral_pow_four
          n r hn k,
        show (∫ z, X z ^ 2 ∂μ) = (1 / 3 : ℝ) by
          simpa only [X, μ] using initialization_standardizedOutputAmplitude_integral_sq n r hn k]
      norm_num

/-- Distinct centered amplitude squares have zero product moment.  This is
the off-diagonal cancellation needed when expanding a weighted covariance
second moment. -/
theorem initialization_standardizedOutputAmplitude_integral_centered_sq_mul_eq_zero
    (n r : ℕ) (hn : n ≠ 0) {k l : Fin n} (hkl : k ≠ l) :
    ∫ z,
      (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3) *
        (initializationStandardizedOutputAmplitudeVector n r z l ^ 2 - 1 / 3)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = 0 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z ↦ initializationStandardizedOutputAmplitudeVector n r z i
  have hμ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμ
  have hlaw (i : Fin n) : HasLaw (X i) (gaussianReal 0 (1 / 3 : ℝ≥0)) μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_hasLaw n r hn i
  have hcenter (i : Fin n) : ∫ z, X i z ^ 2 - 1 / 3 ∂μ = 0 := by
    have hsq : Integrable (fun z ↦ X i z ^ 2) μ :=
      (hlaw i).hasGaussianLaw.memLp_two.integrable_sq
    rw [integral_sub hsq (integrable_const _), integral_const]
    rw [show (∫ z, X i z ^ 2 ∂μ) = (1 / 3 : ℝ) by
      simpa only [X, μ] using initialization_standardizedOutputAmplitude_integral_sq n r hn i]
    norm_num
  have hindep : X k ⟂ᵢ[μ] X l := by
    simpa only [X, μ] using
      (initialization_standardizedOutputAmplitude_iIndepFun n r).indepFun hkl
  have htransform : Measurable (fun x : ℝ ↦ x ^ 2 - 1 / 3) := by
    fun_prop
  calc
    ∫ z, (X k z ^ 2 - 1 / 3) * (X l z ^ 2 - 1 / 3) ∂μ =
        (∫ z, X k z ^ 2 - 1 / 3 ∂μ) * (∫ z, X l z ^ 2 - 1 / 3 ∂μ) := by
          simpa only [Function.comp_apply, Pi.mul_apply] using hindep.integral_comp_mul_comp
            (hlaw k).aemeasurable (hlaw l).aemeasurable
            htransform.aestronglyMeasurable htransform.aestronglyMeasurable
    _ = 0 := by rw [hcenter k, hcenter l, zero_mul]

/-- The complete pair-moment form: only diagonal centered amplitude squares
contribute, each with the exact factor `2 / 9`. -/
theorem initialization_standardizedOutputAmplitude_integral_centered_sq_mul
    (n r : ℕ) (hn : n ≠ 0) (k l : Fin n) :
    ∫ z,
      (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3) *
        (initializationStandardizedOutputAmplitudeVector n r z l ^ 2 - 1 / 3)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = if k = l then (2 / 9 : ℝ) else 0 := by
  by_cases hkl : k = l
  · subst l
    rw [ite_eq_left rfl]
    simpa only [pow_two] using
      initialization_standardizedOutputAmplitude_integral_centered_sq_sq n r hn k
  · rw [ite_eq_right hkl]
    exact initialization_standardizedOutputAmplitude_integral_centered_sq_mul_eq_zero n r hn hkl

/-- A finite deterministic weighted sum of centered amplitude squares has
an integrable square.  This supplies the finite-sum interchange needed by
the covariance Hilbert--Schmidt calculation. -/
theorem integrable_initializationStandardizedOutputAmplitude_sum_centered_sq_sq
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) :
    Integrable (fun z ↦ (∑ k, weight k *
      (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)) ^ 2)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z ↦ initializationStandardizedOutputAmplitudeVector n r z i
  let δ : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z ↦ X i z ^ 2 - 1 / 3
  have hlaw (i : Fin n) : HasLaw (X i) (gaussianReal 0 (1 / 3 : ℝ≥0)) μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_hasLaw n r hn i
  have hXmeas (i : Fin n) : Measurable (X i) := by
    simpa [X, Function.comp_def, initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector] using
      (continuous_const_mul (Real.sqrt (n : ℝ))).measurable.comp
        (measurable_pi_apply (.outputAmplitude i : InitializationCoordinate n r))
  have hdelta_meas (i : Fin n) : Measurable (δ i) := by
    fun_prop
  have hdelta_sq_integrable (i : Fin n) : Integrable (fun z ↦ δ i z ^ 2) μ := by
    have hXsq : Integrable (fun z ↦ X i z ^ 2) μ :=
      (hlaw i).hasGaussianLaw.memLp_two.integrable_sq
    have hXfour : Integrable (fun z ↦ X i z ^ 4) μ := by
      have hmem : MemLp (X i) 4 μ := (hlaw i).hasGaussianLaw.memLp (by norm_num)
      have hEven : Even 4 := ⟨2, by norm_num⟩
      simpa only [Real.norm_eq_abs, hEven.pow_abs] using
        hmem.integrable_norm_pow (show (4 : ℕ) ≠ 0 by norm_num)
    have hrewrite (z : InitializationCoordinate n r → ℝ) :
        δ i z ^ 2 = X i z ^ 4 - (2 / 3 : ℝ) * X i z ^ 2 + 1 / 9 := by
      dsimp only [δ]
      ring
    exact ((hXfour.sub (hXsq.const_mul _)).add (integrable_const _)).congr
      (Filter.Eventually.of_forall fun z ↦ (hrewrite z).symm)
  have hdelta_lp (i : Fin n) : MemLp (δ i) 2 μ :=
    (memLp_two_iff_integrable_sq (hdelta_meas i).aestronglyMeasurable).mpr
      (hdelta_sq_integrable i)
  have hterm (i j : Fin n) : Integrable (fun z ↦
      (weight i * weight j) * (δ i z * δ j z)) μ :=
    ((hdelta_lp i).integrable_mul (hdelta_lp j)).const_mul _
  have hsum : Integrable (fun z ↦ ∑ i, ∑ j,
      (weight i * weight j) * (δ i z * δ j z)) μ := by
    apply integrable_finsetSum Finset.univ
    intro i _
    exact integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
  have hrewrite (z : InitializationCoordinate n r → ℝ) :
      (∑ k, weight k * δ k z) ^ 2 = ∑ i, ∑ j,
        (weight i * weight j) * (δ i z * δ j z) := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact hsum.congr (Filter.Eventually.of_forall fun z ↦ (hrewrite z).symm)

/-- The centered weighted amplitude-square process has its exact diagonal
second moment.  This is the scalar concentration identity to be applied to
the finite Gram entries of the frozen covariance. -/
theorem initialization_standardizedOutputAmplitude_integral_sum_centered_sq_sq
    (n r : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ) :
    ∫ z, (∑ k, weight k *
      (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)) ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (2 / 9 : ℝ) * ∑ k, weight k ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z ↦ initializationStandardizedOutputAmplitudeVector n r z i
  let δ : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z ↦ X i z ^ 2 - 1 / 3
  have hμ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμ
  have hlaw (i : Fin n) : HasLaw (X i) (gaussianReal 0 (1 / 3 : ℝ≥0)) μ := by
    simpa only [X, μ] using initialization_standardizedOutputAmplitude_hasLaw n r hn i
  have hXmeas (i : Fin n) : Measurable (X i) := by
    simpa [X, Function.comp_def, initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector] using
      (continuous_const_mul (Real.sqrt (n : ℝ))).measurable.comp
        (measurable_pi_apply (.outputAmplitude i : InitializationCoordinate n r))
  have hdelta_meas (i : Fin n) : Measurable (δ i) := by
    fun_prop
  have hdelta_sq_integrable (i : Fin n) : Integrable (fun z ↦ δ i z ^ 2) μ := by
    have hXsq : Integrable (fun z ↦ X i z ^ 2) μ :=
      (hlaw i).hasGaussianLaw.memLp_two.integrable_sq
    have hXfour : Integrable (fun z ↦ X i z ^ 4) μ := by
      have hmem : MemLp (X i) 4 μ := (hlaw i).hasGaussianLaw.memLp (by norm_num)
      have hEven : Even 4 := ⟨2, by norm_num⟩
      simpa only [Real.norm_eq_abs, hEven.pow_abs] using
        hmem.integrable_norm_pow (show (4 : ℕ) ≠ 0 by norm_num)
    have hrewrite (z : InitializationCoordinate n r → ℝ) :
        δ i z ^ 2 = X i z ^ 4 - (2 / 3 : ℝ) * X i z ^ 2 + 1 / 9 := by
      dsimp only [δ]
      ring
    exact ((hXfour.sub (hXsq.const_mul _)).add (integrable_const _)).congr
      (Filter.Eventually.of_forall fun z ↦ (hrewrite z).symm)
  have hdelta_lp (i : Fin n) : MemLp (δ i) 2 μ :=
    (memLp_two_iff_integrable_sq (hdelta_meas i).aestronglyMeasurable).mpr
      (hdelta_sq_integrable i)
  have hpair (i j : Fin n) : ∫ z, δ i z * δ j z ∂μ =
      if i = j then (2 / 9 : ℝ) else 0 := by
    simpa only [X, δ, μ] using
      initialization_standardizedOutputAmplitude_integral_centered_sq_mul n r hn i j
  have hterm (i j : Fin n) : Integrable (fun z ↦
      (weight i * weight j) * (δ i z * δ j z)) μ :=
    ((hdelta_lp i).integrable_mul (hdelta_lp j)).const_mul _
  have hsum_sq (z : InitializationCoordinate n r → ℝ) :
      (∑ k, weight k * δ k z) ^ 2 =
        ∑ k, ∑ l, (weight k * weight l) * (δ k z * δ l z) := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  calc
    ∫ z, (∑ k, weight k * δ k z) ^ 2 ∂μ =
        ∫ z, ∑ k, ∑ l, (weight k * weight l) * (δ k z * δ l z) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          exact hsum_sq z
    _ = ∑ k, ∑ l, (weight k * weight l) * (∫ z, δ k z * δ l z ∂μ) := by
      rw [integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro k _
        rw [integral_finsetSum Finset.univ]
        · apply Finset.sum_congr rfl
          intro l _
          rw [integral_const_mul]
        · intro l _
          exact hterm k l
      · intro k _
        exact integrable_finsetSum Finset.univ fun l _ ↦ hterm k l
    _ = ∑ k, weight k ^ 2 * (2 / 9 : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single k]
      · rw [hpair k k, ite_eq_left rfl]
        ring
      · intro l _ hne
        rw [hpair k l, ite_eq_right (Ne.symm hne)]
        ring
      · simp
    _ = (2 / 9 : ℝ) * ∑ k, weight k ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

end

end MMNNTrain
