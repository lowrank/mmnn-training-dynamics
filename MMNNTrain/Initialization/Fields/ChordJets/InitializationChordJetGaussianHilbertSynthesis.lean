import MMNNTrain.Initialization.ProbabilityBounds.InitializationFiniteGaussianSynthesisNormTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetChartIntegratedEnergy
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeProjectedGaussian
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponse

/-!
# Hilbert Gaussian synthesis from finite chart coefficient energy

This module isolates the finite Euclidean source and Hilbert-valued target step.
The chart Hilbert space and the synthesis whose columns are its coefficient
sections are separate analytic constructions.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The column energy bounds the source operator norm. -/
theorem norm_finiteHilbertSynthesis_le_columnEnergy_sqrt
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) :
    ‖S‖ ≤ euclideanBasisHilbertSchmidtNorm S := by
  apply S.opNorm_le_bound (norm_nonneg _)
  intro x
  simpa only [euclideanBasisHilbertSchmidtNorm, mul_comm] using
    norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm S x

/-- A finite Hilbert synthesis has covariance operator norm at most a third
of its column energy.  The bound is independent of the source width. -/
theorem norm_finiteHilbertSynthesis_covariance_le_columnEnergy_div_three
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) :
    ‖(1 / 3 : ℝ) • (S.comp (ContinuousLinearMap.adjoint S))‖ ≤
      (∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2) / 3 := by
  have hnorm := norm_finiteHilbertSynthesis_le_columnEnergy_sqrt S
  have hcomp : ‖S.comp (ContinuousLinearMap.adjoint S)‖ ≤
      euclideanBasisHilbertSchmidtNorm S ^ 2 := by
    calc
      ‖S.comp (ContinuousLinearMap.adjoint S)‖ ≤
          ‖S‖ * ‖ContinuousLinearMap.adjoint S‖ := S.opNorm_comp_le _
      _ = ‖S‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring
      _ ≤ euclideanBasisHilbertSchmidtNorm S ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rw [← euclideanBasisHilbertSchmidtNorm_sq]
  exact (mul_le_mul_of_nonneg_left hcomp (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans_eq
    (by ring)

/-- Every finite continuous Hilbert synthesis of the standardized output
amplitudes is Gaussian. -/
theorem hasGaussianLaw_finiteHilbertSynthesis
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) :
    HasGaussianLaw
      (fun z ↦ S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (initializationProbabilitySpace n r) := by
  exact (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun S

/-- The scalar covariance of the synthesis is exactly the quadratic form
of its one-third Gram operator. -/
theorem covariance_finiteHilbertSynthesis_eq_gram
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hn : n ≠ 0)
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (a b : H) :
    cov[fun z ↦ inner ℝ a
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z ↦ inner ℝ b
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      inner ℝ a (((1 / 3 : ℝ) • (S.comp (ContinuousLinearMap.adjoint S))) b) := by
  rw [covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn S]
  simp [real_inner_smul_right]

/-- The exact squared coefficient mass of the ten chart jets. -/
def frozenChordJetChartCoefficientEnergy
    {n r M : ℕ} (fixed : FixedParameters n r)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, ∑ j : Fin 10, ∑ k : Fin n,
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
      (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k) ^ 2
    ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure

/-- The available width-free chart energy budget. -/
def frozenChordJetChartCoefficientBudget
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ)
    (htarget : Continuous target) : ℝ :=
  (∑ k : Fin n, (outerWeightMatrixEnvironmentOutputAmplitude n r e k) ^ 2) *
    (10 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
      target (fun _ ↦ 1) htarget continuous_const‖ ^ 2)

/-- If a concrete Hilbert synthesis realizes the chart coefficient mass as
its column energy, its covariance has the chart's width-free operator cap.
The column identity is intentionally explicit: this theorem does not identify
an arbitrary Hilbert target with a Sobolev chart space. -/
theorem norm_frozenChordJetHilbertSynthesis_covariance_le_chartBudget
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (hcolumns :
      (∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2) =
        frozenChordJetChartCoefficientEnergy (M := M) fixed e A target) :
    ‖(1 / 3 : ℝ) • (S.comp (ContinuousLinearMap.adjoint S))‖ ≤
      frozenChordJetChartCoefficientBudget (M := M) e A target htarget / 3 := by
  have hchart : frozenChordJetChartCoefficientEnergy (M := M) fixed e A target ≤
      frozenChordJetChartCoefficientBudget (M := M) e A target htarget := by
    exact integral_frozenHiddenTaylorChordJetCoefficient_energy_le_of_frequency
      fixed hn hfrequency e A target htarget
  calc
    ‖(1 / 3 : ℝ) • (S.comp (ContinuousLinearMap.adjoint S))‖ ≤
        (∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2) / 3 :=
      norm_finiteHilbertSynthesis_covariance_le_columnEnergy_div_three S
    _ = frozenChordJetChartCoefficientEnergy (M := M) fixed e A target / 3 := by
      rw [hcolumns]
    _ ≤ frozenChordJetChartCoefficientBudget (M := M) e A target htarget / 3 := by
      exact div_le_div_of_nonneg_right hchart (by norm_num)

/-- The same chart column identity transfers the finite Gaussian norm tail.
This applies to any completed Hilbert realization, including a future
Sobolev chart realization once its column identity is proved. -/
theorem measureReal_frozenChordJetHilbertSynthesis_norm_sq_tail
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (hcolumns :
      (∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2) =
        frozenChordJetChartCoefficientEnergy (M := M) fixed e A target)
    {K : ℝ} (hK : 0 < K)
    (hbudget : frozenChordJetChartCoefficientBudget (M := M) e A target htarget ≤ K)
    (t : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (4 * K / 3) * (t + 1 / 2) ≤
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ≤
      Real.exp (-t) := by
  have hchart : frozenChordJetChartCoefficientEnergy (M := M) fixed e A target ≤
      frozenChordJetChartCoefficientBudget (M := M) e A target htarget :=
    integral_frozenHiddenTaylorChordJetCoefficient_energy_le_of_frequency
      fixed hn hfrequency e A target htarget
  apply measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp_neg
    S (Nat.ne_of_gt hn) hK _ t
  rw [hcolumns]
  exact hchart.trans hbudget

/-- The phase-exposed normal outer-weight matrix remains jointly Gaussian
under any continuous Hilbert synthesis.  This uses the actual conditional
normal kernel, whose independent rows have variance `outerWeightVariance r`.
The map `S` can subsequently be chosen as a chart-field synthesis. -/
theorem hasGaussianLaw_postcompose_hiddenTaylorNormalConditionalKernel
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (S : (Fin n → Fin r → ℝ) →L[ℝ] H) :
    HasGaussianLaw id
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M ep).map S) := by
  let L := S.comp
    (ContinuousLinearMap.snd ℝ (Fin n → Fin r → ℝ) (Fin n → Fin r → ℝ))
  have hPair :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel_hasGaussianLaw
      n r M ep.1
  have hGaussian : HasGaussianLaw L
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M ep.1) := hPair.map_fun L
  have hMap :
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M ep).map S =
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M ep.1).map L := by
    unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    rw [Kernel.prodMkRight_apply, Kernel.snd_apply,
      Measure.map_map S.measurable measurable_snd]
    rfl
  rw [hMap]
  exact hGaussian.isGaussian_map.hasGaussianLaw_id

/-- The initialized normal outer matrix, after exposing the environment and
hidden Taylor phase, has the preceding Hilbert Gaussian conditional kernel. -/
theorem hasCondDistrib_postcompose_hiddenTaylorNormalHilbertSynthesis
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (S : (Fin n → Fin r → ℝ) →L[ℝ] H) :
    HasCondDistrib
      (fun z ↦ S ((initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd))
      (fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst))
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M).map S)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  exact (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
    n r M).comp_left S.measurable

/-- The finite row-tensor synthesis has operator energy controlled by the
coefficient energy, with no factor of `r`.  This is the deterministic part of
the manuscript's `1/r` covariance estimate: the outer matrix entries each
have variance `1/(3r)`, while repeating the synthesis across output
coordinates does not enlarge its operator norm. -/
theorem outerWeightTensorSynthesis_energy_le
    {n r J : ℕ} (d : Fin J → Fin n → ℝ) (x : Fin n → Fin r → ℝ) :
    (∑ j : Fin J, ∑ i : Fin r, (∑ k : Fin n, d j k * x k i) ^ 2) ≤
      (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) *
        (∑ k : Fin n, ∑ i : Fin r, x k i ^ 2) := by
  have hpoint (j : Fin J) (i : Fin r) :
      (∑ k : Fin n, d j k * x k i) ^ 2 ≤
        (∑ k : Fin n, d j k ^ 2) * (∑ k : Fin n, x k i ^ 2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (d j) (fun k ↦ x k i)
  calc
    (∑ j : Fin J, ∑ i : Fin r, (∑ k : Fin n, d j k * x k i) ^ 2) ≤
        ∑ j : Fin J, ∑ i : Fin r,
          (∑ k : Fin n, d j k ^ 2) * (∑ k : Fin n, x k i ^ 2) := by
      exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hpoint j i
    _ = ∑ j : Fin J, (∑ k : Fin n, d j k ^ 2) *
          (∑ k : Fin n, ∑ i : Fin r, x k i ^ 2) := by
      congr 1
      funext j
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) *
          (∑ k : Fin n, ∑ i : Fin r, x k i ^ 2) := by rw [Finset.sum_mul]

/-- Row tensor synthesis from a Euclidean outer-weight matrix to a flattened
finite jet.  The output coordinate `(j,i)` is the `i`th output coordinate of
the `j`th jet. -/
def outerWeightTensorSynthesis
    {n r J : ℕ} (d : Fin J → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] EuclideanSpace ℝ (Fin J × Fin r) := by
  let L : EuclideanSpace ℝ (Fin n × Fin r) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin J × Fin r) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun p ↦ ∑ k : Fin n, d p.1 k * x (k, p.2))
      map_add' := by
        intro x y
        ext p
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring }
  exact ContinuousLinearMap.mk L L.continuous_of_finiteDimensional

/-- The row tensor map has operator norm squared at most the unreplicated
coefficient energy.  This prevents an extra output-width factor. -/
theorem outerWeightTensorSynthesis_norm_sq_le
    {n r J : ℕ} (d : Fin J → Fin n → ℝ) :
    ‖outerWeightTensorSynthesis (r := r) d‖ ^ 2 ≤
      ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 := by
  let B : ℝ := ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpoint (x : EuclideanSpace ℝ (Fin n × Fin r)) :
      ‖outerWeightTensorSynthesis d x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change (∑ p : Fin J × Fin r,
      (∑ k : Fin n, d p.1 k * x (k, p.2)) ^ 2) ≤
        B * ∑ p : Fin n × Fin r, x p ^ 2
    rw [← Finset.univ_product_univ, Finset.sum_product,
      ← Finset.univ_product_univ, Finset.sum_product]
    exact outerWeightTensorSynthesis_energy_le d (fun k i ↦ x (k, i))
  have hnorm : ‖outerWeightTensorSynthesis (r := r) d‖ ≤ Real.sqrt B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsqrt := Real.sqrt_sq_eq_abs (‖outerWeightTensorSynthesis d x‖)
    have hBsq : (Real.sqrt B * ‖x‖) ^ 2 = B * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB]
    have hnonneg : 0 ≤ Real.sqrt B * ‖x‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have h := hpoint x
    rw [← hBsq] at h
    exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp h
  have hsqrt : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB
  calc
    ‖outerWeightTensorSynthesis (r := r) d‖ ^ 2 ≤ (Real.sqrt B) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hnorm
    _ = B := hsqrt

/-- The raw outer-row variance is retained in the covariance Gram of the
finite tensor synthesis.  Its operator norm is `1/(3r)` times the coefficient
energy, rather than one third of the full matrix column energy. -/
theorem outerWeightTensorSynthesis_covariance_opNorm_le
    {n r J : ℕ} (d : Fin J → Fin n → ℝ) :
    ‖(outerWeightVariance r : ℝ) •
      ((outerWeightTensorSynthesis (r := r) d).comp
        (ContinuousLinearMap.adjoint (outerWeightTensorSynthesis (r := r) d)))‖ ≤
      (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) / (3 * (r : ℝ)) := by
  let S := outerWeightTensorSynthesis (r := r) d
  have hcomp : ‖S.comp (ContinuousLinearMap.adjoint S)‖ ≤
      ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 := by
    calc
      ‖S.comp (ContinuousLinearMap.adjoint S)‖ ≤
          ‖S‖ * ‖ContinuousLinearMap.adjoint S‖ := S.opNorm_comp_le _
      _ = ‖S‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring
      _ ≤ ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 :=
        outerWeightTensorSynthesis_norm_sq_le d
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (NNReal.zero_le_coe : 0 ≤ (outerWeightVariance r : ℝ))]
  calc
    (outerWeightVariance r : ℝ) * ‖S.comp (ContinuousLinearMap.adjoint S)‖ ≤
        (outerWeightVariance r : ℝ) *
          (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) :=
      mul_le_mul_of_nonneg_left hcomp NNReal.zero_le_coe
    _ = (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) / (3 * (r : ℝ)) := by
      rw [outerWeightVariance_coe]
      ring

#print axioms outerWeightTensorSynthesis_covariance_opNorm_le

/-- Orthogonal projection of the output rows cannot enlarge the tensor
covariance operator cap.  This form accepts the normal projection selected by
the exposed hidden Taylor environment as `P`. -/
theorem projectedOuterWeightTensorSynthesis_covariance_opNorm_le
    {n r J : ℕ} (d : Fin J → Fin n → ℝ)
    (P : EuclideanSpace ℝ (Fin J × Fin r) →L[ℝ]
      EuclideanSpace ℝ (Fin J × Fin r)) (hP : ‖P‖ ≤ 1) :
    ‖(outerWeightVariance r : ℝ) •
      ((P.comp (outerWeightTensorSynthesis (r := r) d)).comp
        (ContinuousLinearMap.adjoint
          (P.comp (outerWeightTensorSynthesis (r := r) d))))‖ ≤
      (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) / (3 * (r : ℝ)) := by
  let S := outerWeightTensorSynthesis (r := r) d
  let T := P.comp S
  have hT : ‖T‖ ≤ ‖S‖ := by
    calc
      ‖T‖ ≤ ‖P‖ * ‖S‖ := P.opNorm_comp_le S
      _ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg S)
      _ = ‖S‖ := one_mul _
  have hcomp : ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤
      ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 := by
    calc
      ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤
          ‖T‖ * ‖ContinuousLinearMap.adjoint T‖ := T.opNorm_comp_le _
      _ = ‖T‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring
      _ ≤ ‖S‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hT
      _ ≤ ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 :=
        outerWeightTensorSynthesis_norm_sq_le d
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (NNReal.zero_le_coe : 0 ≤ (outerWeightVariance r : ℝ))]
  calc
    (outerWeightVariance r : ℝ) * ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤
        (outerWeightVariance r : ℝ) *
          (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) :=
      mul_le_mul_of_nonneg_left hcomp NNReal.zero_le_coe
    _ = (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) / (3 * (r : ℝ)) := by
      rw [outerWeightVariance_coe]
      ring

#print axioms projectedOuterWeightTensorSynthesis_covariance_opNorm_le

/-- The ten concrete chord-jet coefficient rows satisfy the `1/r` tensor
covariance cap at every chart point, after any contractive output projection.
The actual normal projection is the intended choice of `P`. -/
theorem projectedFrozenChordJetTensorCovariance_opNorm_le
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (p : ℝ × ℝ)
    (P : EuclideanSpace ℝ (Fin 10 × Fin r) →L[ℝ]
      EuclideanSpace ℝ (Fin 10 × Fin r)) (hP : ‖P‖ ≤ 1) :
    let d : Fin 10 → Fin n → ℝ := fun j k ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k
    ‖(outerWeightVariance r : ℝ) •
      ((P.comp (outerWeightTensorSynthesis (r := r) d)).comp
        (ContinuousLinearMap.adjoint (P.comp (outerWeightTensorSynthesis (r := r) d))))‖ ≤
      frozenChordJetChartCoefficientBudget (M := M) e A target htarget /
        (3 * (r : ℝ)) := by
  intro d
  have henergy : (∑ j : Fin 10, ∑ k : Fin n, d j k ^ 2) ≤
      frozenChordJetChartCoefficientBudget (M := M) e A target htarget := by
    exact frozenHiddenTaylorChordJetCoefficient_energy_le fixed hn hfrequency
      e A target htarget p.1 p.2
  calc
    ‖(outerWeightVariance r : ℝ) •
        ((P.comp (outerWeightTensorSynthesis (r := r) d)).comp
          (ContinuousLinearMap.adjoint (P.comp (outerWeightTensorSynthesis (r := r) d))))‖ ≤
        (∑ j : Fin 10, ∑ k : Fin n, d j k ^ 2) / (3 * (r : ℝ)) :=
      projectedOuterWeightTensorSynthesis_covariance_opNorm_le d P hP
    _ ≤ frozenChordJetChartCoefficientBudget (M := M) e A target htarget /
          (3 * (r : ℝ)) := by
      exact div_le_div_of_nonneg_right henergy (by positivity)

#print axioms projectedFrozenChordJetTensorCovariance_opNorm_le

#print axioms outerWeightTensorSynthesis_energy_le

#print axioms norm_frozenChordJetHilbertSynthesis_covariance_le_chartBudget
#print axioms measureReal_frozenChordJetHilbertSynthesis_norm_sq_tail
#print axioms hasGaussianLaw_postcompose_hiddenTaylorNormalConditionalKernel
#print axioms hasCondDistrib_postcompose_hiddenTaylorNormalHilbertSynthesis

end

end MMNNTrain
