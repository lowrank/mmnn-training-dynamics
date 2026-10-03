import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightFlatGaussianLaw
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeStandardization
import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetActualNormalTensorChernoff
import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetActualFlatGaussianLaw

/-!
# Raw outer Gaussian law from standardized amplitudes

An independent standardized-amplitude block of size `n*r`, scaled by
`r⁻¹ᐟ²` and reindexed as matrix entries, has exactly the raw outer-weight
matrix law. This is the law transfer for the finite tensor Chernoff bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- A flat Gaussian source realized on the standardized-amplitude probability
space, with the raw outer-weight variance in every coordinate. -/
def scaledStandardizedAmplitudeFlatVector (n r : ℕ)
    (z : InitializationCoordinate (n * r) r → ℝ) :
    EuclideanSpace ℝ (Fin n × Fin r) :=
  WithLp.toLp 2 (fun p ↦ Real.sqrt (1 / (r : ℝ)) *
    initializationStandardizedOutputAmplitudeVector (n * r) r z (finProdFinEquiv p))

/-- The scaled standardized source has exactly the flat raw outer-weight
Gaussian product law. -/
theorem scaledStandardizedAmplitudeFlatVector_map_eq_rawOuterGaussian
    (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    (initializationProbabilitySpace (n * r) r :
      Measure (InitializationCoordinate (n * r) r → ℝ)).map
        (scaledStandardizedAmplitudeFlatVector n r) =
      (Measure.pi (fun _ : Fin n × Fin r ↦
        gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2) := by
  let μ : Measure (InitializationCoordinate (n * r) r → ℝ) :=
    initializationProbabilitySpace (n * r) r
  let σ : ℝ := Real.sqrt (1 / (r : ℝ))
  let Y : (Fin n × Fin r) → (InitializationCoordinate (n * r) r → ℝ) → ℝ :=
    fun p z ↦ σ * initializationStandardizedOutputAmplitudeVector (n * r) r z
      (finProdFinEquiv p)
  have hnr : n * r ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hn hr)
  have hvariance : (outerWeightVariance r : ℝ≥0) =
      NNReal.mk (σ ^ 2) (sq_nonneg _) * (1 / 3 : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, outerWeightVariance_coe,
      Real.sq_sqrt (by positivity : 0 ≤ 1 / (r : ℝ))]
    norm_num [σ]
  have hIndep : iIndepFun Y μ := by
    have hpre := (initialization_standardizedOutputAmplitude_iIndepFun (n * r) r).precomp
      (g := finProdFinEquiv) finProdFinEquiv.injective
    have hscaled := hpre.comp (fun _ ↦ fun x : ℝ ↦ σ * x)
      (fun _ ↦ (continuous_const_mul σ).measurable)
    simpa only [Y, μ, Function.comp_def] using hscaled
  have hEach (p : Fin n × Fin r) :
      HasLaw (Y p) (gaussianReal 0 (outerWeightVariance r)) μ := by
    have h := gaussianReal_const_mul
      (initialization_standardizedOutputAmplitude_hasLaw (n * r) r hnr
        (finProdFinEquiv p)) σ
    rw [← hvariance] at h
    simpa [Y, μ] using h
  have hPi : HasLaw (fun z p ↦ Y p z)
      (Measure.pi (fun _ : Fin n × Fin r ↦
        gaussianReal 0 (outerWeightVariance r))) μ :=
    hIndep.hasLaw_pi hEach
  have hY : Measurable (fun z ↦ (fun p ↦ Y p z)) := by
    have hstd : Measurable
        (initializationStandardizedOutputAmplitudeVector (n * r) r) := by
      exact (initialAmplitudeStandardizationContinuousLinearMap (n * r)).measurable.comp
        (measurable_pi_lambda _ fun k ↦
          measurable_pi_apply (InitializationCoordinate.outputAmplitude k))
    exact measurable_pi_lambda _ fun p ↦
      measurable_const.mul
        ((measurable_pi_apply (finProdFinEquiv p)).comp hstd)
  change μ.map (fun z ↦ WithLp.toLp 2 (fun p ↦ Y p z)) = _
  calc
    μ.map (fun z ↦ WithLp.toLp 2 (fun p ↦ Y p z)) =
        (μ.map (fun z ↦ fun p ↦ Y p z)).map (WithLp.toLp 2) := by
      rw [Measure.map_map (by fun_prop) hY]
      rfl
    _ = _ := by rw [hPi.map_eq]

/-- The flat scaled source is the reindexed canonical Euclidean amplitude
source used by the finite projected-tensor Chernoff theorem. -/
theorem scaledStandardizedAmplitudeFlatVector_eq_reindex
    (n r : ℕ) (z : InitializationCoordinate (n * r) r → ℝ) :
    scaledStandardizedAmplitudeFlatVector n r z =
      Real.sqrt (1 / (r : ℝ)) •
        outerWeightFlatSourceReindex n r
          (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z) := by
  ext p
  simp [scaledStandardizedAmplitudeFlatVector, outerWeightFlatSourceReindex,
    initializationStandardizedOutputAmplitudeEuclideanVector,
    LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- Rowwise normal projection commutes with the finite coefficient tensor
synthesis. -/
theorem outerWeightTensorSynthesis_normalFlatMap_eq_projected
    (n r M J : ℕ) (d : Fin J → Fin n → ℝ)
    (e : OuterWeightMatrixEnvironment n r)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) :
    outerWeightTensorSynthesis (r := r) d
      (outerWeightMatrixEuclideanCoordinates n r (outerWeightNormalFlatMap n r M e x)) =
      actualNormalTensorProjection n r M J e (outerWeightTensorSynthesis (r := r) d x) := by
  let Q := outerWeightNormalProjection r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
  ext p
  rcases p with ⟨j, i⟩
  rw [outerWeightTensorSynthesis_matrix_apply]
  simp_rw [outerWeightNormalFlatMap_row_eq_projection]
  change (∑ k : Fin n, d j k * Q (WithLp.toLp 2 (fun h : Fin r ↦ x (k, h))) i) =
    Q (WithLp.toLp 2 (fun h : Fin r ↦ ∑ k : Fin n, d j k * x (k, h))) i
  have hvector : (WithLp.toLp 2 (fun h : Fin r ↦ ∑ k : Fin n, d j k * x (k, h))) =
      ∑ k : Fin n, d j k • WithLp.toLp 2 (fun h : Fin r ↦ x (k, h)) := by
    ext h
    simp
  rw [hvector, map_sum]
  simp [map_smul, Finset.sum_apply, smul_eq_mul]

/-- The actual phase-exposed normal tensor jet has the law of the scaled
standardized finite Gaussian synthesis. -/
theorem actualNormalTensorJetConditionalKernel_eq_scaledSynthesis_map
    (n r M J : ℕ) (hn : 0 < n) (hr : 0 < r)
    (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    actualNormalTensorJetConditionalKernel n r M J d ep =
      (initializationProbabilitySpace (n * r) r :
        Measure (InitializationCoordinate (n * r) r → ℝ)).map
        (fun z ↦ scaledActualNormalTensorSynthesis n r M J d ep.1
          (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z)) := by
  let μ : Measure (InitializationCoordinate (n * r) r → ℝ) :=
    initializationProbabilitySpace (n * r) r
  let F : EuclideanSpace ℝ (Fin n × Fin r) → EuclideanSpace ℝ (Fin J × Fin r) :=
    fun x ↦ outerWeightTensorSynthesis (r := r) d
      (outerWeightMatrixEuclideanCoordinates n r
        (outerWeightNormalFlatMap n r M ep.1 x))
  have hF : Measurable F := by
    exact ((outerWeightTensorSynthesis (r := r) d).comp
      (outerWeightMatrixEuclideanCoordinates n r)).measurable.comp
        (measurable_outerWeightNormalFlatMap n r M ep.1)
  have hstd : Measurable
      (initializationStandardizedOutputAmplitudeVector (n * r) r) := by
    exact (initialAmplitudeStandardizationContinuousLinearMap (n * r)).measurable.comp
      (measurable_pi_lambda _ fun k ↦
        measurable_pi_apply (InitializationCoordinate.outputAmplitude k))
  have hsource : Measurable (scaledStandardizedAmplitudeFlatVector n r) := by
    unfold scaledStandardizedAmplitudeFlatVector
    apply (by fun_prop : Measurable (WithLp.toLp 2 :
      (Fin n × Fin r → ℝ) → EuclideanSpace ℝ (Fin n × Fin r))).comp
    exact measurable_pi_lambda _ fun p ↦
      measurable_const.mul ((measurable_pi_apply (finProdFinEquiv p)).comp hstd)
  have hpoint (z : InitializationCoordinate (n * r) r → ℝ) :
      F (scaledStandardizedAmplitudeFlatVector n r z) =
        scaledActualNormalTensorSynthesis n r M J d ep.1
          (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z) := by
    rw [scaledStandardizedAmplitudeFlatVector_eq_reindex]
    rw [show F (Real.sqrt (1 / (r : ℝ)) • outerWeightFlatSourceReindex n r
        (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z)) =
      actualNormalTensorProjection n r M J ep.1
        (outerWeightTensorSynthesis (r := r) d
          (Real.sqrt (1 / (r : ℝ)) • outerWeightFlatSourceReindex n r
            (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z))) from
      outerWeightTensorSynthesis_normalFlatMap_eq_projected n r M J d ep.1 _]
    simp [scaledActualNormalTensorSynthesis]
  calc
    actualNormalTensorJetConditionalKernel n r M J d ep =
        ((Measure.pi (fun _ : Fin n × Fin r ↦
          gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)).map F := by
      exact actualNormalTensorJetConditionalKernel_eq_flatGaussian_map n r M J d ep
    _ = (μ.map (scaledStandardizedAmplitudeFlatVector n r)).map F := by
      rw [scaledStandardizedAmplitudeFlatVector_map_eq_rawOuterGaussian n r hn hr]
    _ = μ.map (F ∘ scaledStandardizedAmplitudeFlatVector n r) := by
      rw [Measure.map_map hF hsource]
    _ = μ.map (fun z ↦ scaledActualNormalTensorSynthesis n r M J d ep.1
          (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z)) := by
      congr 1
      funext z
      exact hpoint z

/-- The actual phase-exposed normal tensor jet inherits the finite projected
Gaussian `exp (-r)` tail. -/
theorem actualNormalTensorJetConditionalKernel_norm_sq_tail
    {n r M J : ℕ} (hn : 0 < n) (hr : 0 < r)
    (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {K : ℝ} (hK : 0 < K)
    (henergy : (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) ≤ 3 * K) :
    (actualNormalTensorJetConditionalKernel n r M J d ep).real
      {x | 6 * K ≤ ‖x‖ ^ 2} ≤ Real.exp (-(r : ℝ)) := by
  let f : (InitializationCoordinate (n * r) r → ℝ) →
      EuclideanSpace ℝ (Fin J × Fin r) := fun z ↦
    scaledActualNormalTensorSynthesis n r M J d ep.1
      (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z)
  have hf : Measurable f := by
    have hstd : Measurable
        (initializationStandardizedOutputAmplitudeVector (n * r) r) := by
      exact (initialAmplitudeStandardizationContinuousLinearMap (n * r)).measurable.comp
        (measurable_pi_lambda _ fun k ↦
          measurable_pi_apply (InitializationCoordinate.outputAmplitude k))
    exact (scaledActualNormalTensorSynthesis n r M J d ep.1).measurable.comp
      ((EuclideanSpace.equiv (Fin (n * r)) ℝ).symm.continuous.measurable.comp hstd)
  have hB : MeasurableSet {x : EuclideanSpace ℝ (Fin J × Fin r) | 6 * K ≤ ‖x‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [actualNormalTensorJetConditionalKernel_eq_scaledSynthesis_map n r M J hn hr d ep]
  change ((Measure.map f (initializationProbabilitySpace (n * r) r))
    {x | 6 * K ≤ ‖x‖ ^ 2}).toReal ≤ _
  rw [Measure.map_apply hf hB]
  exact measureReal_scaledActualNormalTensorSynthesis_norm_sq_ge_exp_neg_rank
    hn hr d ep.1 hK henergy

#print axioms scaledStandardizedAmplitudeFlatVector_map_eq_rawOuterGaussian
#print axioms actualNormalTensorJetConditionalKernel_norm_sq_tail

end

end MMNNTrain
