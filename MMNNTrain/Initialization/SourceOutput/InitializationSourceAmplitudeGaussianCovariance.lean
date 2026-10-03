import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeProjectedGaussian
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovariance
import MMNNTrain.Scaffold.Probability.SmallBall.GaussianHilbertCovarianceFiveSmallBall
import MMNNTrain.Scaffold.Probability.SmallBall.GaussianFiniteNetHilbertSmallBall

/-!
Exact Gaussian covariance for continuous postcompositions of the source
amplitude operator.

The manuscript's point/chord fields will be obtained by choosing the
postcomposition to encode the phase-conditioned target operator.  This file
supplies the probabilistic equality only; compactness and a uniform fifth
singular-value margin remain separate analytic obligations.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A continuous linear postcomposition of the Euclidean source-amplitude
operator preserves Gaussianity. -/
theorem hasGaussianLaw_postcompose_sourceInitialAmplitudeL2HilbertEuclidean
    {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    (e : NonAmplitudeEnvironment n r)
    (A : InitialAmplitudeL2HilbertField r →L[ℝ] F) :
    HasGaussianLaw
      (fun z => A (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) := by
  exact (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun
    (A.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e))

/-- Every continuous linear postcomposition of the Euclidean source-amplitude
operator has covariance one third of its deterministic Gram operator. -/
theorem covariance_postcompose_sourceInitialAmplitudeL2HilbertEuclidean
    {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (A : InitialAmplitudeL2HilbertField r →L[ℝ] F) (a b : F) :
    cov[fun z => inner ℝ a
          (A (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
      fun z => inner ℝ b
          (A (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
      initializationProbabilitySpace n r] =
      (1 / 3 : ℝ) * inner ℝ a
        ((A.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e))
          (ContinuousLinearMap.adjoint
            (A.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)) b)) := by
  exact covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn
    (A.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)) a b

/-- In a finite-dimensional target, rescaling the source map by `√(1 / 3)`
turns the preceding covariance into the literal `H H†` form used by the
five-direction Gaussian small-ball theorem. -/
theorem covariance_postcompose_sourceInitialAmplitudeL2HilbertEuclidean_eq_gram
    {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (A : InitialAmplitudeL2HilbertField r →L[ℝ] F) (a b : F) :
    let H : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] F :=
      (Real.sqrt (1 / 3 : ℝ) •
        (A.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e))).toLinearMap
    cov[fun z => inner ℝ a
          (A (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
      fun z => inner ℝ b
          (A (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
      initializationProbabilitySpace n r] =
      inner ℝ a ((H ∘ₗ H.adjoint) b) := by
  let L : InitialAmplitudeEuclideanSpace n →L[ℝ] F :=
    A.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)
  change cov[fun z => inner ℝ a
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z => inner ℝ b
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      inner ℝ a
        (((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap ∘ₗ
          (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint) b)
  rw [covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn L]
  have hadjoint : (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint =
      (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L).toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    simp
  rw [hadjoint]
  change (1 / 3 : ℝ) * inner ℝ a (L (ContinuousLinearMap.adjoint L b)) =
    inner ℝ a
      (Real.sqrt (1 / 3 : ℝ) •
        L (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L b))
  rw [map_smul, smul_smul, real_inner_smul_right]
  rw [Real.mul_self_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ))]

/-- A fifth singular-value margin for a finite-dimensional continuous
postcomposition of the source operator gives the manuscript's five Gaussian
small-ball directions.  The theorem is conditional only on that deterministic
margin; establishing it uniformly over the eventual point/chord chart is a
separate analytic step. -/
theorem exists_orthonormal_finFive_projection_smallBall_of_postcompose_sourceAmplitude
    {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (A : InitialAmplitudeL2HilbertField r →L[ℝ] F)
    {σ u : ℝ} (hσ : 0 < σ)
    (hsingular : σ ≤
      LinearMap.singularValues
        ((Real.sqrt (1 / 3 : ℝ) •
          (A.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e))).toLinearMap)
        4) :
    ∃ a : Fin 5 → F, Orthonormal ℝ a ∧
      (initializationProbabilitySpace n r)
        {z | ∀ i, |inner ℝ (a i)
          (A (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))| ≤ u} ≤
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  simpa using exists_orthonormal_finFive_projection_smallBall_of_covariance_eq_gram
    (hasGaussianLaw_postcompose_sourceInitialAmplitudeL2HilbertEuclidean e A)
    ((Real.sqrt (1 / 3 : ℝ) •
      (A.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e))).toLinearMap)
    (fun a b => covariance_postcompose_sourceInitialAmplitudeL2HilbertEuclidean_eq_gram hn e A a b)
    hσ hsingular

/-- A finite family of finite-dimensional source-amplitude postcompositions
has the literal finite-net small-ball bound once every rescaled source map
has the same fifth singular-value margin.  A future compact chart needs only
provide this finite family and margin before applying the result. -/
theorem measure_exists_norm_le_of_finite_postcompose_sourceAmplitude_fifthMargin
    {ι : Type*} {n r : ℕ} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (A : ι → InitialAmplitudeL2HilbertField r →L[ℝ] F)
    {σ u : ℝ} (hσ : 0 < σ)
    (hsingular : ∀ p, σ ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (A p).comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap)
      4) :
    (initializationProbabilitySpace n r)
      {z | ∃ p, ‖A p (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  simpa using measure_exists_norm_le_of_finite_hilbertGaussian_fifthMargin
    (fun p z => A p (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
    (fun p => (Real.sqrt (1 / 3 : ℝ) •
      (A p).comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap)
    (fun p => hasGaussianLaw_postcompose_sourceInitialAmplitudeL2HilbertEuclidean e (A p))
    (fun p a b =>
      covariance_postcompose_sourceInitialAmplitudeL2HilbertEuclidean_eq_gram
        hn e (A p) a b)
    hσ hsingular

/-- A finite-net approximation of a source-amplitude postcomposition family
transfers its net small-ball estimate to every chart point.  All later chart
geometry is isolated in the displayed deterministic approximation hypothesis. -/
theorem measure_exists_norm_le_of_postcompose_sourceAmplitude_fifthMargin_of_finite_net
    {ι κ : Type*} {n r : ℕ} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (A : κ → InitialAmplitudeL2HilbertField r →L[ℝ] F) (net : ι → κ)
    {σ u δ : ℝ} (hσ : 0 < σ)
    (hsingular : ∀ i, σ ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (A (net i)).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap)
      4)
    (hcover : ∀ k z, ∃ i,
      ‖A k (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
        A (net i) (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ δ) :
    (initializationProbabilitySpace n r)
      {z | ∃ k, ‖A k (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
          ENNReal.ofReal (2 * (u + δ))) ^ 5 := by
  simpa using measure_exists_norm_le_of_hilbertGaussian_fifthMargin_of_finite_net
    (fun k z => A k (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) net
    (fun i => (Real.sqrt (1 / 3 : ℝ) •
      (A (net i)).comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap)
    (fun i => hasGaussianLaw_postcompose_sourceInitialAmplitudeL2HilbertEuclidean e (A (net i)))
    (fun i a b =>
      covariance_postcompose_sourceInitialAmplitudeL2HilbertEuclidean_eq_gram
        hn e (A (net i)) a b)
    hσ hsingular hcover

end

end MMNNTrain
