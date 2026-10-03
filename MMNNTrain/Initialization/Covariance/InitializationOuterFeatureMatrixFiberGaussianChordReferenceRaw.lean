import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReference
import MMNNTrain.Initialization.Covariance.InitializationPopulationCovarianceFixedBlockQuadraticLowerBound

/-!
The averaged fixed-fiber Gaussian chord kernel as the raw same-row covariance.

This identifies the deterministic kernel representation with the pre-existing
unconditional covariance calculation, allowing its fixed-block lower profile
to be reused without a parallel covariance model.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The averaged fixed-fiber Gaussian chord kernel is the unconditional
same-row covariance of any initialized outer feature. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_eq_rawCovariance
    {n r : ℕ} (k : Fin n) (x y : ℝ) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y =
      ∫ z, outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x *
        outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := outerFeatureMatrixEnvironmentTuple n r
  let R : (InitializationCoordinate n r → ℝ) → ℝ × (Fin r → ℝ) := fun z ↦
    initializationOuterFeatureRowPair n r k z
  let ν : Measure (ℝ × (Fin r → ℝ)) := μ.map R
  let f : (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ))) → ℝ :=
    fun p ↦ Real.sin (p.2.1 + outerFeatureMatrixRowPhaseOffset p.1 k p.2.2 x) *
      Real.sin (p.2.1 + outerFeatureMatrixRowPhaseOffset p.1 k p.2.2 y)
  let _ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hE : Measurable E := by
    dsimp [E, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _ fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)
  have hR : Measurable R := by
    dsimp [R, initializationOuterFeatureRowPair]
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  let _ : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map hR.aemeasurable
  have hRindependent : IndepFun R E μ := by
    let h := (initialization_outerFeatureMatrix_indepFun_environment n r).comp
      (measurable_pi_apply k) measurable_id
    refine h.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
    · intro z
      change (initializationOuterFeatureMatrix n r z) k =
        initializationOuterFeatureRowPair n r k z
      rfl
    · intro z
      rfl
  have hjoint : μ.map (fun z ↦ (E z, R z)) = (μ.map E).prod ν := by
    calc
      μ.map (fun z ↦ (E z, R z)) = (μ.map E).prod (μ.map R) :=
        hRindependent.symm.map_prod_eq_prod_map_map hE.aemeasurable hR.aemeasurable
      _ = (μ.map E).prod ν := by rfl
  have hfMeas : Measurable f := by
    have hoffset (t : ℝ) : Measurable (fun p :
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixRowPhaseOffset p.1 k p.2.2 t) := by
      unfold outerFeatureMatrixRowPhaseOffset
      fun_prop
    exact ((measurable_fst.comp measurable_snd).add (hoffset x)).sin |>.mul
      ((measurable_fst.comp measurable_snd).add (hoffset y)).sin
  have hf : Integrable f ((μ.map E).prod ν) := by
    refine Integrable.of_bound hfMeas.aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have hfmap : AEStronglyMeasurable f (μ.map (fun z ↦ (E z, R z))) := by
    rw [hjoint]
    exact hf.aestronglyMeasurable
  have hfeature (z : InitializationCoordinate n r → ℝ) (t : ℝ) :
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k t =
        Real.sin ((R z).1 + outerFeatureMatrixRowPhaseOffset (E z) k (R z).2 t) := by
    rfl
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
  change (∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) x y ∂μ) = _
  calc
    ∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) x y ∂μ =
        ∫ z, ∫ p, f (E z, p) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      simpa only [f, ν, μ, outerFeatureMatrixFiberGaussianChordKernel] using
        (outerFeatureMatrixFiberRow_sine_covariance_eq_gaussian_chord (E z) k x y).symm
    _ = ∫ e, ∫ p, f (e, p) ∂ν ∂μ.map E := by
      exact (MeasureTheory.integral_map hE.aemeasurable
        hf.integral_prod_left.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂(μ.map E).prod ν := by
      exact (MeasureTheory.integral_prod f hf).symm
    _ = ∫ p, f p ∂μ.map (fun z ↦ (E z, R z)) := by rw [hjoint]
    _ = ∫ z, f (E z, R z) ∂μ := by
      exact MeasureTheory.integral_map (hE.prodMk hR).aemeasurable hfmap
    _ = ∫ z, outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x *
        outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      change Real.sin ((R z).1 + outerFeatureMatrixRowPhaseOffset (E z) k (R z).2 x) *
          Real.sin ((R z).1 + outerFeatureMatrixRowPhaseOffset (E z) k (R z).2 y) = _
      rw [← hfeature z x, ← hfeature z y]

/-- The averaged fixed-fiber Gaussian chord kernel inherits the explicit
fixed-block covariance lower profile. -/
theorem fixedBlock_quadraticProfile_le_gaussianChordReferenceKernel
    {n r : ℕ} (k : Fin n) (x y : ℝ) :
    (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
      (Real.toNNReal ((trainableVariance n : ℝ) * (n : ℝ) * (x - y) ^ 2) : ℝ)))⁻¹) / 2 ≤
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
  rw [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_eq_rawCovariance k x y]
  exact initialization_outerFeature_sameRow_population_covariance_ge_fixedBlock_quadraticBound
    k x y

end

end MMNNTrain
