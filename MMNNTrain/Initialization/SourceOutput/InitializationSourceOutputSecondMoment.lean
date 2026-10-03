import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputFiniteRankTrace
import Mathlib.Probability.Moments.Covariance

/-!
The dimension-free second moment of the initialized source output.

The source output is a finite Gaussian synthesis.  Although its input has
`n` coordinates, the normalized outer-feature map has Hilbert--Schmidt mass
at most one.  This file records the exact second-moment identity before any
tail optimization.  It is the economical fallback for the initial residual
cap: Markov already supplies a polylogarithmic high-probability envelope;
the positive quadratic Chernoff route can later sharpen that envelope.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Every standardized output-amplitude coordinate is centered. -/
theorem initialization_standardizedOutputAmplitude_mean
    (n r : ℕ) (hn : n ≠ 0) (k : Fin n) :
    ∫ z, initializationStandardizedOutputAmplitudeVector n r z k
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = 0 := by
  rw [(initialization_standardizedOutputAmplitude_hasLaw n r hn k).integral_eq]
  simp

/-- The exact covariance computation gives the product moment of any two
standardized output-amplitude coordinates. -/
private theorem initialization_standardizedOutputAmplitude_integral_mul
    (n r : ℕ) (hn : n ≠ 0) (k l : Fin n) :
    ∫ z, initializationStandardizedOutputAmplitudeVector n r z k *
        initializationStandardizedOutputAmplitudeVector n r z l
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      if k = l then (1 / 3 : ℝ) else 0 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z ↦ initializationStandardizedOutputAmplitudeVector n r z i
  have hX (i : Fin n) : MemLp (X i) 2 μ :=
    (initialization_standardizedOutputAmplitude_hasLaw n r hn i).hasGaussianLaw.memLp_two
  by_cases hkl : k = l
  · subst l
    rw [ite_eq_left rfl]
    have hvariance : ∫ z, initializationStandardizedOutputAmplitudeVector n r z k ^ 2
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) = (1 / 3 : ℝ) := by
      rw [← variance_of_integral_eq_zero
        (initialization_standardizedOutputAmplitude_hasLaw n r hn k).aemeasurable]
      · rw [(initialization_standardizedOutputAmplitude_hasLaw n r hn k).variance_eq,
          variance_id_gaussianReal]
        norm_num
      · simpa only [X, μ] using initialization_standardizedOutputAmplitude_mean n r hn k
    simpa only [pow_two] using hvariance
  · rw [ite_eq_right hkl]
    have hcov : cov[X k, X l; μ] = 0 :=
      (initialization_standardizedOutputAmplitude_iIndepFun n r).indepFun hkl |>.covariance_eq_zero
        (hX k) (hX l)
    rw [covariance_eq_sub (hX k) (hX l)] at hcov
    have hmean_k : ∫ z, X k z ∂μ = 0 := by
      simpa only [X, μ] using initialization_standardizedOutputAmplitude_mean n r hn k
    have hmean_l : ∫ z, X l z ∂μ = 0 := by
      simpa only [X, μ] using initialization_standardizedOutputAmplitude_mean n r hn l
    rw [hmean_k, hmean_l] at hcov
    have hproduct : ∫ z, X k z * X l z ∂μ = 0 := by
      simpa only [Pi.mul_apply, zero_mul, sub_zero] using hcov
    simpa only [X, μ] using hproduct

/-- The squared source-output norm has exactly one-third times the
Hilbert--Schmidt mass of the deterministic normalized synthesis map. -/
theorem integral_norm_sq_sourceInitialAmplitudeOutput_eq
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    ∫ z, ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (1 / 3 : ℝ) * ∑ k : Fin n,
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  let ξ : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  let f : Fin n → Lp ℝ 2 normalizedIntervalMeasure :=
    fun k ↦ T (EuclideanSpace.basisFun (Fin n) ℝ k)
  have hX (k : Fin n) : MemLp (X k) 2 μ :=
    (initialization_standardizedOutputAmplitude_hasLaw n r hn k).hasGaussianLaw.memLp_two
  have hrepresentation (z : InitializationCoordinate n r → ℝ) :
      T (ξ z) = ∑ k : Fin n, X k z • f k := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (ξ z)]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, X, ξ, f]
    rfl
  have hnormsq (z : InitializationCoordinate n r → ℝ) :
      ‖T (ξ z)‖ ^ 2 = ∑ k : Fin n, ∑ l : Fin n,
        (X k z * X l z) * inner ℝ (f k) (f l) := by
    rw [hrepresentation, ← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [real_inner_comm]
    ring
  calc
    ∫ z, ‖T (ξ z)‖ ^ 2 ∂μ =
        ∫ z, ∑ k : Fin n, ∑ l : Fin n,
          (X k z * X l z) * inner ℝ (f k) (f l) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            exact hnormsq z
    _ = ∑ k : Fin n, ∑ l : Fin n,
        (∫ z, X k z * X l z ∂μ) * inner ℝ (f k) (f l) := by
          rw [integral_finsetSum Finset.univ]
          · apply Finset.sum_congr rfl
            intro k _
            rw [integral_finsetSum Finset.univ]
            · apply Finset.sum_congr rfl
              intro l _
              rw [integral_mul_const]
            · intro l _
              exact (hX k).integrable_mul (hX l) |>.mul_const _
          · intro k _
            exact integrable_finsetSum Finset.univ fun l _ ↦
              (hX k).integrable_mul (hX l) |>.mul_const _
    _ = ∑ k : Fin n, (1 / 3 : ℝ) * inner ℝ (f k) (f k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_eq_single k]
          · rw [initialization_standardizedOutputAmplitude_integral_mul n r hn k k]
            simp
          · intro l _ hne
            rw [initialization_standardizedOutputAmplitude_integral_mul n r hn k l,
              ite_eq_right (Ne.symm hne)]
            ring
          · simp
    _ = (1 / 3 : ℝ) * ∑ k : Fin n, ‖f k‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [real_inner_self_eq_norm_sq]
    _ = (1 / 3 : ℝ) * ∑ k : Fin n,
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by rfl

/-- Uniformly over the frozen non-amplitude environment, the initialized
source-output energy has second moment at most `1 / 3`. -/
theorem integral_norm_sq_sourceInitialAmplitudeOutput_le_one_third
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    ∫ z, ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) ≤ 1 / 3 := by
  rw [integral_norm_sq_sourceInitialAmplitudeOutput_eq hn e]
  have hsum := sum_norm_sq_sourceInitialAmplitudeOutput_basisFun_le_one hn e
  calc
    (1 / 3 : ℝ) * ∑ k : Fin n,
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ (1 / 3 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 1 / 3 := by ring

/-- The squared source-output norm is integrable at every frozen
non-amplitude environment. -/
theorem integrable_norm_sq_sourceInitialAmplitudeOutput
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    Integrable (fun z ↦
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  let ξ : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  have hinput : MemLp ξ 2 μ :=
    (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).memLp_two
  have hmem : MemLp (fun z ↦ T (ξ z)) 2 μ := hinput.continuousLinearMap_comp T
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

/-- A width-free Markov tail for the frozen initialized source output.  The
rate is deliberately only quadratic in the displayed radius; it is already
enough to obtain a fixed logarithmic residual envelope at any prescribed
inverse-logarithmic failure charge. -/
theorem measureReal_norm_sourceInitialAmplitudeOutput_ge_le_one_div_three_mul_sq
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
      (1 / 3 : ℝ) / radius ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2
  have henergy_nonneg : 0 ≤ᵐ[μ] energy :=
    Filter.Eventually.of_forall fun z ↦ sq_nonneg _
  have henergy_integrable : Integrable energy μ := by
    simpa only [energy, μ] using integrable_norm_sq_sourceInitialAmplitudeOutput e
  have hmoment : ∫ z, energy z ∂μ ≤ 1 / 3 := by
    simpa only [energy, μ] using
      integral_norm_sq_sourceInitialAmplitudeOutput_le_one_third hn e
  have hmarkov : radius ^ 2 * μ.real {z | radius ^ 2 ≤ energy z} ≤ 1 / 3 := by
    calc
      radius ^ 2 * μ.real {z | radius ^ 2 ≤ energy z} ≤ ∫ z, energy z ∂μ :=
        mul_meas_ge_le_integral_of_nonneg henergy_nonneg henergy_integrable (radius ^ 2)
      _ ≤ 1 / 3 := hmoment
  have hsubset :
      {z | radius ≤
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ⊆
        {z | radius ^ 2 ≤ energy z} := by
    intro z hz
    exact (sq_le_sq₀ hradius.le (norm_nonneg _)).mpr hz
  calc
    μ.real {z | radius ≤
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
        μ.real {z | radius ^ 2 ≤ energy z} := measureReal_mono hsubset
    _ ≤ (1 / 3 : ℝ) / radius ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hradius)]
      simpa [mul_comm] using hmarkov

end

end MMNNTrain
