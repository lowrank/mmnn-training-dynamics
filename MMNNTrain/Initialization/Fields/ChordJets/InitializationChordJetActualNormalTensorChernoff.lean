import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetActualNormalTensorBridge
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalFlatGaussianLaw
import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetActualFlatGaussianLaw
import MMNNTrain.Model.MathematicalAdapters.GaussianHilbertTraceOperatorTail

/-!
# Chernoff preparation for the actual normal tensor jet

The exact conditional covariance operator has a trace of order one and an
operator norm of order `1/r`.  The finite Gaussian law is the phase-exposed
normal matrix law, rather than an amplitude surrogate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Reindex the flat Euclidean source by its row and output coordinates. -/
def outerWeightFlatSourceReindex (n r : ℕ) :
    InitialAmplitudeEuclideanSpace (n * r) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n × Fin r) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finProdFinEquiv : Fin n × Fin r ≃ Fin (n * r))).symm

/-- The normal tensor synthesis as a map from the standardized finite
Gaussian source.  Scaling by `r⁻¹ᐟ²` converts variance `1/3` to `1/(3r)`. -/
def scaledActualNormalTensorSynthesis
    (n r M J : ℕ) (d : Fin J → Fin n → ℝ)
    (e : OuterWeightMatrixEnvironment n r) :
    InitialAmplitudeEuclideanSpace (n * r) →L[ℝ]
      EuclideanSpace ℝ (Fin J × Fin r) :=
  Real.sqrt (1 / (r : ℝ)) •
    (((actualNormalTensorProjection n r M J e).comp
      (outerWeightTensorSynthesis (r := r) d)).comp
      (outerWeightFlatSourceReindex n r).toContinuousLinearMap)

/-- Reindexing carries canonical source basis vectors to the corresponding
row/output coordinate basis vectors. -/
theorem outerWeightFlatSourceReindex_basisFun
    (n r : ℕ) (m : Fin (n * r)) :
    outerWeightFlatSourceReindex n r
      (EuclideanSpace.basisFun (Fin (n * r)) ℝ m) =
      EuclideanSpace.basisFun (Fin n × Fin r) ℝ (finProdFinEquiv.symm m) := by
  ext p
  simp [outerWeightFlatSourceReindex, EuclideanSpace.basisFun_apply]

/-- The squared output norm of one raw matrix coordinate factors into its
jet-column energy and the normal-projected output-coordinate energy. -/
theorem actualProjectedTensorSynthesis_basis_norm_sq
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (e : OuterWeightMatrixEnvironment n r) (k : Fin n) (i : Fin r) :
    ‖((actualNormalTensorProjection n r M J e).comp
      (outerWeightTensorSynthesis (r := r) d))
      (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, i))‖ ^ 2 =
      (∑ j : Fin J, d j k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
          (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [actualProjectedTensorSynthesis_apply_basisFun]
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- The standardized-source synthesis has column energy bounded by the
unreplicated jet coefficient energy. -/
theorem scaledActualNormalTensorSynthesis_columnEnergy_le
    {n r M J : ℕ} (hr : 0 < r) (d : Fin J → Fin n → ℝ)
    (e : OuterWeightMatrixEnvironment n r) :
    (∑ m : Fin (n * r),
      ‖scaledActualNormalTensorSynthesis n r M J d e
        (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2) ≤
      ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 := by
  let Q := outerWeightNormalProjection r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
  let T := (actualNormalTensorProjection n r M J e).comp
    (outerWeightTensorSynthesis (r := r) d)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hterm (k : Fin n) (i : Fin r) :
      ‖scaledActualNormalTensorSynthesis n r M J d e
        (EuclideanSpace.basisFun (Fin (n * r)) ℝ (finProdFinEquiv (k, i)))‖ ^ 2 =
      (1 / (r : ℝ)) * (∑ j : Fin J, d j k ^ 2) *
        ‖Q (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 := by
    change ‖(Real.sqrt (1 / (r : ℝ)) • T.comp
      (outerWeightFlatSourceReindex n r).toContinuousLinearMap)
      (EuclideanSpace.basisFun (Fin (n * r)) ℝ (finProdFinEquiv (k, i)))‖ ^ 2 = _
    change ‖Real.sqrt (1 / (r : ℝ)) • T
      (outerWeightFlatSourceReindex n r
        (EuclideanSpace.basisFun (Fin (n * r)) ℝ (finProdFinEquiv (k, i))))‖ ^ 2 = _
    rw [outerWeightFlatSourceReindex_basisFun, Equiv.symm_apply_apply,
      norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (1 / (r : ℝ))),
      actualProjectedTensorSynthesis_basis_norm_sq]
    ring
  have hcoord :
      (∑ m : Fin (n * r),
        ‖scaledActualNormalTensorSynthesis n r M J d e
          (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2) =
      ∑ p : Fin n × Fin r,
        (1 / (r : ℝ)) * (∑ j : Fin J, d j p.1 ^ 2) *
          ‖Q (EuclideanSpace.basisFun (Fin r) ℝ p.2)‖ ^ 2 := by
    rw [show (∑ m : Fin (n * r),
        ‖scaledActualNormalTensorSynthesis n r M J d e
          (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2) =
      ∑ p : Fin n × Fin r,
        ‖scaledActualNormalTensorSynthesis n r M J d e
          (EuclideanSpace.basisFun (Fin (n * r)) ℝ (finProdFinEquiv p))‖ ^ 2 by
      simpa using (Equiv.sum_comp (finProdFinEquiv : Fin n × Fin r ≃ Fin (n * r))
        (fun m ↦ ‖scaledActualNormalTensorSynthesis n r M J d e
          (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2)).symm]
    exact Finset.sum_congr rfl fun p _ ↦ hterm p.1 p.2
  rw [hcoord, ← Finset.univ_product_univ, Finset.sum_product]
  have hnorm (i : Fin r) : ‖Q (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 ≤ 1 := by
    have h := (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)ᗮ
      |>.norm_starProjection_apply_le (EuclideanSpace.basisFun (Fin r) ℝ i)
    have hb : ‖EuclideanSpace.basisFun (Fin r) ℝ i‖ = 1 := by simp
    rw [hb] at h
    change ‖Q (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ≤ 1 at h
    simpa only [one_pow] using
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr h
  have hnonneg (k : Fin n) : 0 ≤ (1 / (r : ℝ)) *
      (∑ j : Fin J, d j k ^ 2) := by positivity
  calc
    (∑ k : Fin n, ∑ i : Fin r,
      (1 / (r : ℝ)) * (∑ j : Fin J, d j k ^ 2) *
        ‖Q (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2) ≤
      ∑ k : Fin n, ∑ _i : Fin r,
        (1 / (r : ℝ)) * (∑ j : Fin J, d j k ^ 2) := by
      exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm i) (hnonneg k)
    _ = ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 := by
      simp only [Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      rw [Finset.sum_comm]
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
      simp [Finset.mul_sum, hrne]

/-- The standardized-source covariance of the actual projected tensor
synthesis retains the same `1/(3r)` operator cap. -/
theorem scaledActualNormalTensorSynthesis_covariance_opNorm_le
    {n r M J : ℕ} (hr : 0 < r) (d : Fin J → Fin n → ℝ)
    (e : OuterWeightMatrixEnvironment n r) :
    ‖(1 / 3 : ℝ) •
      ((scaledActualNormalTensorSynthesis n r M J d e).comp
        (ContinuousLinearMap.adjoint
          (scaledActualNormalTensorSynthesis n r M J d e)))‖ ≤
      (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) / (3 * (r : ℝ)) := by
  let T := (actualNormalTensorProjection n r M J e).comp
    (outerWeightTensorSynthesis (r := r) d)
  let R := (outerWeightFlatSourceReindex n r).toContinuousLinearMap
  let S := scaledActualNormalTensorSynthesis n r M J d e
  let E : ℝ := ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hT : ‖T‖ ^ 2 ≤ E := by
    have hnorm : ‖T‖ ≤ ‖outerWeightTensorSynthesis (r := r) d‖ := by
      calc
        ‖T‖ ≤ ‖actualNormalTensorProjection n r M J e‖ *
            ‖outerWeightTensorSynthesis (r := r) d‖ :=
          (actualNormalTensorProjection n r M J e).opNorm_comp_le _
        _ ≤ 1 * ‖outerWeightTensorSynthesis (r := r) d‖ :=
          mul_le_mul_of_nonneg_right
            (actualNormalTensorProjection_norm_le_one n r M J e) (norm_nonneg _)
        _ = ‖outerWeightTensorSynthesis (r := r) d‖ := one_mul _
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm).trans
      (outerWeightTensorSynthesis_norm_sq_le d)
  have hR : ‖R‖ ≤ 1 := by
    apply R.opNorm_le_bound (by norm_num)
    intro x
    change ‖outerWeightFlatSourceReindex n r x‖ ≤ 1 * ‖x‖
    simp
  have hS : ‖S‖ ≤ Real.sqrt (1 / (r : ℝ)) * ‖T‖ := by
    change ‖Real.sqrt (1 / (r : ℝ)) • T.comp R‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt (1 / (r : ℝ)) * ‖T.comp R‖ ≤
          Real.sqrt (1 / (r : ℝ)) * (‖T‖ * ‖R‖) :=
        mul_le_mul_of_nonneg_left (T.opNorm_comp_le R) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (1 / (r : ℝ)) * ‖T‖ := by
        exact mul_le_mul_of_nonneg_left
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hR (norm_nonneg T))
          (Real.sqrt_nonneg _)
  have hSsq : ‖S‖ ^ 2 ≤ (1 / (r : ℝ)) * E := by
    calc
      ‖S‖ ^ 2 ≤ (Real.sqrt (1 / (r : ℝ)) * ‖T‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr hS
      _ = (1 / (r : ℝ)) * ‖T‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (1 / (r : ℝ)) * E :=
        mul_le_mul_of_nonneg_left hT (by positivity)
  have hgram : ‖S.comp (ContinuousLinearMap.adjoint S)‖ = ‖S‖ ^ 2 := by
    have h := ContinuousLinearMap.norm_adjoint_comp_self
      (ContinuousLinearMap.adjoint S)
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    simpa only [LinearIsometryEquiv.norm_map, pow_two] using h
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), hgram]
  calc
    (1 / 3 : ℝ) * ‖S‖ ^ 2 ≤ (1 / 3 : ℝ) * ((1 / (r : ℝ)) * E) :=
      mul_le_mul_of_nonneg_left hSsq (by norm_num)
    _ = E / (3 * (r : ℝ)) := by ring

/-- The finite projected tensor synthesis has an `exp (-r)` squared-norm
tail under the standardized Gaussian source law.  The next theorem transfers
this source law to the actual phase-exposed normal fiber. -/
theorem measureReal_scaledActualNormalTensorSynthesis_norm_sq_ge_exp_neg_rank
    {n r M J : ℕ} (hn : 0 < n) (hr : 0 < r)
    (d : Fin J → Fin n → ℝ) (e : OuterWeightMatrixEnvironment n r)
    {K : ℝ} (hK : 0 < K)
    (henergy : (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) ≤ 3 * K) :
    (initializationProbabilitySpace (n * r) r :
      Measure (InitializationCoordinate (n * r) r → ℝ)).real
      {z | 6 * K ≤
        ‖scaledActualNormalTensorSynthesis n r M J d e
          (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z)‖ ^ 2} ≤
      Real.exp (-(r : ℝ)) := by
  have hnr : n * r ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hn hr)
  have htrace : (∑ m : Fin (n * r),
      ‖scaledActualNormalTensorSynthesis n r M J d e
        (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2) ≤ 3 * K :=
    (scaledActualNormalTensorSynthesis_columnEnergy_le hr d e).trans henergy
  have hcov : ‖(1 / 3 : ℝ) •
      ((scaledActualNormalTensorSynthesis n r M J d e).comp
        (ContinuousLinearMap.adjoint
          (scaledActualNormalTensorSynthesis n r M J d e)))‖ ≤
      K / (r : ℝ) := by
    have hbase := scaledActualNormalTensorSynthesis_covariance_opNorm_le (M := M) hr d e
    calc
      _ ≤ (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) / (3 * (r : ℝ)) := hbase
      _ ≤ (3 * K) / (3 * (r : ℝ)) :=
        div_le_div_of_nonneg_right henergy (by positivity)
      _ = K / (r : ℝ) := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)]
  exact measureReal_finiteHilbertGaussian_norm_sq_ge_six_trace_exp_neg_rank
    (scaledActualNormalTensorSynthesis n r M J d e) hnr hr hK htrace hcov

/-- The normal projection of one flat outer-weight row is exactly the
environment-selected Euclidean normal projector. -/
theorem outerWeightNormalFlatMap_row_eq_projection
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (k : Fin n) (i : Fin r) :
    outerWeightNormalFlatMap n r M e x k i =
      outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (WithLp.toLp 2 (fun h : Fin r ↦ x (k, h))) i := by
  unfold outerWeightNormalFlatMap
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix]
  have h := outerWeightNormalProjectionMatrix_mulVec r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
    (fun h : Fin r ↦ x (k, h))
  exact congrArg (fun v : Fin r → ℝ ↦ v i) h

#print axioms measureReal_scaledActualNormalTensorSynthesis_norm_sq_ge_exp_neg_rank

/-- The trace of the actual normal tensor jet covariance is the coefficient
energy times the dimension of the selected normal complement and the raw
outer-weight variance. -/
theorem actualNormalTensorJetCovarianceMatrix_trace_eq
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (actualNormalTensorJetCovarianceMatrix n r M J d ep).trace =
      (outerWeightVariance r : ℝ) *
        (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) *
          (Module.finrank ℝ
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)ᗮ : ℝ) := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  unfold Matrix.trace Matrix.diag
  change (∑ p : Fin J × Fin r,
    cov[(fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x p),
      (fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x p);
      actualNormalTensorJetConditionalKernel n r M J d ep]) = _
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [actualNormalTensorJetConditionalKernel_covariance_apply,
    real_inner_self_eq_norm_sq]
  simp only [← pow_two]
  calc
    (∑ j : Fin J, ∑ i : Fin r,
      (outerWeightVariance r : ℝ) * (∑ k : Fin n, d j k ^ 2) *
        ‖outerWeightNormalProjection r V
          (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2) =
        ∑ j : Fin J, ((outerWeightVariance r : ℝ) *
          (∑ k : Fin n, d j k ^ 2)) *
          (Module.finrank ℝ Vᗮ : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum,
        sum_norm_sq_outerWeightNormalProjection_basisFun_eq_finrank_orthogonal]
    _ = (outerWeightVariance r : ℝ) *
        (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) *
          (Module.finrank ℝ Vᗮ : ℝ) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- The actual finite normal tensor jet has a width-free conditional
covariance trace cap. -/
theorem actualNormalTensorJetCovarianceMatrix_trace_le
    {n r M J : ℕ} (hr : 0 < r) (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (actualNormalTensorJetCovarianceMatrix n r M J d ep).trace ≤
      (1 / 3 : ℝ) * ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  have hrank : (Module.finrank ℝ Vᗮ : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show Module.finrank ℝ Vᗮ ≤ r by
      simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le Vᗮ)
  have henergy : 0 ≤ (outerWeightVariance r : ℝ) *
      (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) :=
    mul_nonneg NNReal.zero_le_coe
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [actualNormalTensorJetCovarianceMatrix_trace_eq]
  calc
    (outerWeightVariance r : ℝ) *
        (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) *
          (Module.finrank ℝ Vᗮ : ℝ) ≤
      (outerWeightVariance r : ℝ) *
        (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hrank henergy
    _ = (1 / 3 : ℝ) * ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 := by
      rw [outerWeightVariance_coe]
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)]

#print axioms actualNormalTensorJetCovarianceMatrix_trace_le

end

end MMNNTrain
