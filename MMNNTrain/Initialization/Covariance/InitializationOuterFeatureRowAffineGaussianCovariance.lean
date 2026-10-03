import MMNNTrain.Model.MathematicalAdapters.ConditionalPhaseProduct
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixConditionalLaw
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowParametricGaussianPhase

/-!
The universal one-row Gaussian phase calculation behind frozen feature
covariances.  The two deterministic vectors are supplied by a later feature
model; this file performs only the outer phase and outer-weight average.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Averaging one initialized outer phase and one Gaussian outer-weight row
turns an arbitrary pair of deterministic hidden vectors into their Gaussian
chord covariance factor. -/
theorem integral_outerFeatureRowPair_sine_affine_covariance_eq_gaussian
    {n r : ℕ} (k : Fin n) (a b : Fin r → ℝ) :
    (∫ p, Real.sin (p.1 + ∑ i, p.2 i * a i) *
      Real.sin (p.1 + ∑ i, p.2 i * b i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) / 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (Fin r → ℝ) := μ.map (initializationOuterWeightRowVector n r k)
  let d : Fin r → ℝ := fun i ↦ a i - b i
  let L : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    ∑ i, d i * z (.outerWeight k i)
  let f : ℝ × (Fin r → ℝ) → ℝ := fun p ↦
    Real.sin (p.1 + ∑ i, p.2 i * a i) * Real.sin (p.1 + ∑ i, p.2 i * b i)
  have hν : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      (measurable_initializationOuterWeightRowVector n r k).aemeasurable
  let _ : IsProbabilityMeasure ν := hν
  have hsumMeas (c : Fin r → ℝ) : Measurable (fun w : Fin r → ℝ ↦
      ∑ i, w i * c i) := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).mul measurable_const
  have hsumMeas' (c : Fin r → ℝ) : Measurable (fun w : Fin r → ℝ ↦
      ∑ i, c i * w i) := by
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul (measurable_pi_apply i)
  have hLmeas : Measurable L := by
    dsimp [L]
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul
      (measurable_pi_apply (.outerWeight k i : InitializationCoordinate n r))
  have hcosMeas : Measurable (fun u : ℝ ↦ Real.cos u / 2) := by
    fun_prop
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  rw [show ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) = fullPeriodUniformMeasure.prod ν by
      change μ.map (initializationOuterFeatureRowPair n r k) = fullPeriodUniformMeasure.prod ν
      exact (initialization_outerFeatureRowPair_hasLaw n r k).map_eq]
  change (∫ p, f p ∂fullPeriodUniformMeasure.prod ν) = _
  calc
    (∫ p, f p ∂fullPeriodUniformMeasure.prod ν) =
        ∫ q, f q.swap ∂ν.prod fullPeriodUniformMeasure := by
          exact (integral_prod_swap f).symm
    _ = ∫ w, Real.cos (∑ i, w i * a i - ∑ i, w i * b i) / 2 ∂ν := by
          simpa [f, Prod.swap, add_comm] using
            integral_sin_add_mul_sin_add_prod_fullPeriodUniformMeasure ν
              (fun w ↦ ∑ i, w i * a i) (fun w ↦ ∑ i, w i * b i)
              (hsumMeas a) (hsumMeas b)
    _ = ∫ w, Real.cos (∑ i, d i * w i) / 2 ∂ν := by
          apply integral_congr_ae
          filter_upwards with w
          congr 2
          dsimp [d]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ∫ z, Real.cos (L z) / 2 ∂μ := by
          rw [show ν = μ.map (initializationOuterWeightRowVector n r k) by rfl]
          apply MeasureTheory.integral_map
          · exact (measurable_initializationOuterWeightRowVector n r k).aemeasurable
          · exact (hcosMeas.comp (hsumMeas' d)).aestronglyMeasurable
    _ = Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, d i ^ 2 / 2)) / 2 := by
          have hGaussian := initialization_outerWeight_row_weighted_hasGaussianLaw n r k d
          have hmean := initialization_outerWeight_row_weighted_mean n r k d
          have hvariance := initialization_outerWeight_row_weighted_variance n r k d
          have hnonneg : 0 ≤ (outerWeightVariance r : ℝ) * ∑ i, d i ^ 2 := by
            apply mul_nonneg NNReal.zero_le_coe
            exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
          calc
            (∫ z, Real.cos (L z) / 2 ∂μ) =
                ∫ u, Real.cos u / 2 ∂μ.map L := by
                  exact (MeasureTheory.integral_map hLmeas.aemeasurable
                    hcosMeas.aestronglyMeasurable).symm
            _ = ∫ u, Real.cos u / 2 ∂gaussianReal μ[L] Var[L; μ].toNNReal := by
                  rw [hGaussian.map_eq_gaussianReal]
            _ = Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, d i ^ 2 / 2)) / 2 := by
                  change μ[L] = 0 at hmean
                  change Var[L; μ] = (outerWeightVariance r : ℝ) * ∑ i, d i ^ 2 at hvariance
                  rw [integral_div, hmean, hvariance]
                  have hcoe : ((((outerWeightVariance r : ℝ) * ∑ i, d i ^ 2).toNNReal :
                      NNReal) : ℝ) = (outerWeightVariance r : ℝ) * ∑ i, d i ^ 2 :=
                    Real.coe_toNNReal _ hnonneg
                  have hcos := integral_cos_mul_gaussianReal_zero
                    (((outerWeightVariance r : ℝ) * ∑ i, d i ^ 2).toNNReal) 1
                  have hcos' : (∫ u, Real.cos u ∂gaussianReal 0
                      ((outerWeightVariance r : ℝ) * ∑ i, d i ^ 2).toNNReal) =
                      Real.exp (-((((outerWeightVariance r : ℝ) * ∑ i, d i ^ 2).toNNReal :
                        NNReal) : ℝ) / 2) := by
                    convert hcos using 1 <;> ring
                  rw [hcos']
                  rw [hcoe]
                  congr 2
                  rw [← Finset.sum_div]
                  ring
    _ = Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) / 2 := by
          rfl

/-- Full-period phase averaging gives the identical affine Gaussian chord
factor for cosine rows. -/
theorem integral_outerFeatureRowPair_cosine_affine_covariance_eq_gaussian
    {n r : ℕ} (k : Fin n) (a b : Fin r → ℝ) :
    (∫ p, Real.cos (p.1 + ∑ i, p.2 i * a i) *
      Real.cos (p.1 + ∑ i, p.2 i * b i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) / 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (Fin r → ℝ) := μ.map (initializationOuterWeightRowVector n r k)
  have hν : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      (measurable_initializationOuterWeightRowVector n r k).aemeasurable
  let _ : IsProbabilityMeasure ν := hν
  rw [show ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) = fullPeriodUniformMeasure.prod ν by
      change μ.map (initializationOuterFeatureRowPair n r k) = fullPeriodUniformMeasure.prod ν
      exact (initialization_outerFeatureRowPair_hasLaw n r k).map_eq]
  let f : ℝ × (Fin r → ℝ) → ℝ := fun p ↦
    Real.sin (p.1 + ∑ i, p.2 i * a i) * Real.sin (p.1 + ∑ i, p.2 i * b i)
  let g : ℝ × (Fin r → ℝ) → ℝ := fun p ↦
    Real.cos (p.1 + ∑ i, p.2 i * a i) * Real.cos (p.1 + ∑ i, p.2 i * b i)
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  calc
    (∫ p, g p ∂fullPeriodUniformMeasure.prod ν) =
        ∫ q, g q.swap ∂ν.prod fullPeriodUniformMeasure := by
          exact (integral_prod_swap g).symm
    _ = ∫ q, f q.swap ∂ν.prod fullPeriodUniformMeasure := by
          simpa [f, g, Prod.swap, add_comm] using
            (integral_sin_add_mul_sin_add_prod_fullPeriodUniformMeasure_eq_cos ν
              (fun w ↦ ∑ i, w i * a i) (fun w ↦ ∑ i, w i * b i)
              (by
                apply Finset.measurable_sum
                intro i _
                exact (measurable_pi_apply i).mul measurable_const)
              (by
                apply Finset.measurable_sum
                intro i _
                exact (measurable_pi_apply i).mul measurable_const)).symm
    _ = ∫ p, f p ∂fullPeriodUniformMeasure.prod ν :=
          integral_prod_swap f
    _ = ∫ p, f p ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := by
          rw [show ((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
                (initializationOuterFeatureRowPair n r k)) =
              fullPeriodUniformMeasure.prod ν by
            change μ.map (initializationOuterFeatureRowPair n r k) =
              fullPeriodUniformMeasure.prod ν
            exact (initialization_outerFeatureRowPair_hasLaw n r k).map_eq]
    _ = _ := by
          simpa only [f] using
            integral_outerFeatureRowPair_sine_affine_covariance_eq_gaussian k a b

end

end MMNNTrain
