import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationRawSameRowPopulationCovariance
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordQuadraticProfile

/-!
The exact fixed-block reduction of an initialized same-row outer-feature
population covariance.  It is an identity at the raw initialization law only:
no lower chord, shell, empirical, or adaptive-dynamics conclusion is made.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The fixed-block coefficient vector of a hidden-coordinate source chord. -/
def uniformFixedBlockHiddenChordCoefficient (n : ℕ) (x y : ℝ)
    (u : UniformFixedBlock n) : Fin n → ℝ :=
  fun j => Real.sin (u.1 j * x + u.2.1 j) - Real.sin (u.1 j * y + u.2.1 j)

/-- The outer-row complementary-environment chord energy is the literal
squared norm of the raw initialized hidden-coordinate chord vector. -/
theorem initializationOuterWeightRowHiddenCoordinateChordSq_apply_environment
    (n r : ℕ) (k : Fin n) (x y : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationOuterWeightRowHiddenCoordinateChordSq n r k x y
      (outerWeightRowEnvironmentTuple n r k z) =
      ∑ i, (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2 := by
  unfold initializationOuterWeightRowHiddenCoordinateChordSq
  apply Finset.sum_congr rfl
  intro i _
  rw [outerWeightRowHiddenCoordinateDifferenceCoefficient_apply_environment]

/-- The initial same-row outer-feature covariance is exactly the average,
over the uniform fixed block, of the finite product of hidden-row quadratic
Gaussian factors. -/
theorem initialization_outerFeature_sameRow_population_covariance_fixedBlock_quadraticProfile
    {n r : ℕ} (k : Fin n) (x y : ℝ) :
    (∫ z, outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x *
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))) =
      ∫ u, (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
        (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2) : ℝ)))⁻¹) / 2
      ∂Measure.map (initializationUniformFixedBlock n r)
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let U := initializationUniformFixedBlock n r
  let K := uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y
  let Y : (InitializationCoordinate n r → ℝ) → Fin r → ℝ := fun z i =>
    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y
  have houterEnvMeas : Measurable (outerWeightRowEnvironmentTuple n r k) := by
    unfold outerWeightRowEnvironmentTuple
    exact measurable_pi_lambda _ fun q => measurable_pi_apply _
  have houterChordSqMeas : Measurable
      (initializationOuterWeightRowHiddenCoordinateChordSq n r k x y) := by
    unfold initializationOuterWeightRowHiddenCoordinateChordSq
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_pi_apply i).comp
      (measurable_outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y)).pow_const 2
  have houterIntegrandMeas : Measurable (fun e => Real.exp
      (-((outerWeightVariance r : ℝ) *
        initializationOuterWeightRowHiddenCoordinateChordSq n r k x y e / 2)) / 2) := by
    fun_prop
  have hcond : HasCondDistrib Y U K μ := by
    simpa only [Y, U, K, μ] using
      initialization_hiddenCoordinateChordVector_hasCondDistrib_uniformFixedBlock n r x y
  let _ : IsProbabilityMeasure
      (Measure.map (initializationHiddenWeightMatrix n r) μ) :=
    Measure.isProbabilityMeasure_map (measurable_initializationHiddenWeightMatrix n r).aemeasurable
  let _ : IsMarkovKernel K := by
    dsimp [K, uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_uniformFixedBlockHiddenCoordinateChordVector n r x y)
  let _ : IsProbabilityMeasure (Measure.map U μ) :=
    Measure.isProbabilityMeasure_map hcond.aemeasurable_fst
  have hF_meas : Measurable (fun p : UniformFixedBlock n × (Fin r → ℝ) =>
      Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, p.2 i ^ 2 / 2)) / 2) := by
    fun_prop
  have hF_int : Integrable (fun p : UniformFixedBlock n × (Fin r → ℝ) =>
      Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, p.2 i ^ 2 / 2)) / 2)
      (Measure.map U μ ⊗ₘ K) := by
    apply Integrable.of_mem_Icc 0 (1 / 2) hF_meas.aemeasurable
    filter_upwards with p
    have hdiv : 0 ≤ (outerWeightVariance r : ℝ) * ∑ i, p.2 i ^ 2 / 2 := by
      apply mul_nonneg NNReal.zero_le_coe
      exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by norm_num)
    have hexp : Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, p.2 i ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hdiv)
    constructor
    · positivity
    · linarith [hexp]
  rw [initialization_outerFeature_sameRow_population_covariance_profile k x y]
  rw [integral_map houterEnvMeas.aemeasurable houterIntegrandMeas.aestronglyMeasurable]
  rw [show (fun z : InitializationCoordinate n r → ℝ => Real.exp
      (-((outerWeightVariance r : ℝ) *
        initializationOuterWeightRowHiddenCoordinateChordSq n r k x y
          (outerWeightRowEnvironmentTuple n r k z) / 2)) / 2) =
      (fun z => Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (Y z i) ^ 2 / 2)) / 2) by
        funext z
        rw [initializationOuterWeightRowHiddenCoordinateChordSq_apply_environment]
        simp only [Y]
        have hsum : ((outerWeightVariance r : ℝ) * ∑ i,
            (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
              hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2) / 2 =
            (outerWeightVariance r : ℝ) * ∑ i,
              (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
                hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2 / 2 := by
          calc
            ((outerWeightVariance r : ℝ) * ∑ i,
                (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
                  hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2) / 2 =
                ∑ i, ((outerWeightVariance r : ℝ) *
                  (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
                    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2) / 2 := by
                  rw [Finset.mul_sum Finset.univ, Finset.sum_div]
            _ = ∑ i, (outerWeightVariance r : ℝ) *
                ((hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
                  hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2 / 2) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
            _ = _ := by
                  rw [← Finset.mul_sum Finset.univ]
        rw [hsum]]
  calc
    (∫ z, Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (Y z i) ^ 2 / 2)) / 2 ∂μ) =
        ∫ p, Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, p.2 i ^ 2 / 2)) / 2
          ∂(Measure.map U μ ⊗ₘ K) := by
            simpa only [Function.comp_apply, Y] using
              hcond.integral_comp hF_meas.aestronglyMeasurable
    _ = ∫ u, ∫ v, Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, v i ^ 2 / 2)) / 2
          ∂K u ∂Measure.map U μ := by
            exact Measure.integral_compProd hF_int
    _ = ∫ u, (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
        (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2) : ℝ)))⁻¹) / 2
          ∂Measure.map U μ := by
            apply integral_congr_ae
            filter_upwards with u
            rw [integral_div]
            rw [show K u =
              uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u by rfl]
            rw [uniformFixedBlockHiddenCoordinateChordVector_conditional_quadraticProfile n r x y
              (outerWeightVariance r : ℝ) NNReal.zero_le_coe u]
            rfl

end

end MMNNTrain
