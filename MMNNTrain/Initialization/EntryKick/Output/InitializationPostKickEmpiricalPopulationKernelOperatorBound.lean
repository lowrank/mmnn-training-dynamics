import MMNNTrain.Model.Operators.NormalizedUniformKernelOperatorBound
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelHoeffding
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceOperator
import MMNNTrain.Initialization.EntryKick.Output.InitializationActualPostKickStrictSplitBridge
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixConditionalLaw
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickEmpiricalPopulationActionTransfer

/-!
# Literal post-kick empirical/population kernel operator comparison

The finite-rank initialized output-feature covariance and the population
Gaussian covariance operator are represented by the empirical-minus-
population fixed-curve kernel.  The normalized uniform-kernel estimate then
turns a pointwise deviation bound into an operator-norm bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private theorem measurable_postKickFixedCurveEmpiricalCovarianceKernel_section
    {n r : ℕ} (Theta : C(ℝ, Fin r → ℝ))
    (rows : Fin n → ℝ × (Fin r → ℝ)) (x : ℝ) :
    Measurable (postKickFixedCurveEmpiricalCovarianceKernel Theta rows x) := by
  unfold postKickFixedCurveEmpiricalCovarianceKernel postKickFixedCurveCovarianceRow
  fun_prop

private theorem measurable_postKickPopulationGaussianCovarianceKernel_section
    {r : ℕ} (Theta : C(ℝ, Fin r → ℝ)) (x : ℝ) :
    Measurable (postKickPopulationGaussianCovarianceKernel r Theta x) := by
  unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
  fun_prop

private theorem abs_postKickFixedCurveEmpiricalCovarianceKernel_le_one
    {n r : ℕ} (hn : n ≠ 0) (Theta : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (x y : ℝ) :
    |postKickFixedCurveEmpiricalCovarianceKernel Theta rows x y| ≤ 1 := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  unfold postKickFixedCurveEmpiricalCovarianceKernel
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
  calc
    (n : ℝ)⁻¹ * |∑ k, postKickFixedCurveCovarianceRow Theta x y (rows k)| ≤
        (n : ℝ)⁻¹ * ∑ k, |postKickFixedCurveCovarianceRow Theta x y (rows k)| := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (1 : ℝ) := by
      gcongr with k
      exact abs_le.mpr (postKickFixedCurveCovarianceRow_mem_Icc Theta x y (rows k))
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- A literal post-kick output feature is the fixed-curve row feature formed
from its decoded initial outer phase and weight row. -/
theorem initializationPostFirstKick_outerFeature_eq_fixedCurveRow
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (k : Fin n) (x : ℝ) :
    outerFeature (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) k x =
      Real.sin ((initializationOuterFeatureMatrix n r z k).1 +
        ∑ i, (initializationOuterFeatureMatrix n r z k).2 i *
          initializationPostFirstKickHiddenCurveContinuousMap target expansion z x i) := by
  rfl

/-- The literal empirical covariance action is represented almost everywhere
by its fixed-curve empirical kernel. -/
theorem initializationPostFirstKickOutputFeatureCovariance_coeFn_ae
    {n r : ℕ} (_hn : n ≠ 0) (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z f =ᵐ[normalizedIntervalMeasure]
      fun x ↦ ∫ y,
        postKickFixedCurveEmpiricalCovarianceKernel
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
          (initializationOuterFeatureMatrix n r z) x y * f y
        ∂normalizedIntervalMeasure := by
  let fixed := (decodeInitialization z).1
  let updated := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let phi : Fin n → Lp ℝ 2 normalizedIntervalMeasure :=
    fun k ↦ outerFeatureL2 fixed updated k
  have hphi (k : Fin n) : phi k =ᵐ[normalizedIntervalMeasure]
      outerFeature fixed updated k := outerFeatureL2_coeFn_ae fixed updated k
  have hinner (k : Fin n) :
      inner ℝ (phi k) f =
        ∫ y, outerFeature fixed updated k y * f y ∂normalizedIntervalMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hphi k] with y hy
    rw [hy, Real.inner_apply]
  have hsumCoe := Lp.coeFn_finsetSum Finset.univ
    (fun k ↦ InnerProductSpace.rankOne ℝ (phi k) (phi k) f)
  have hscaleCoe := Lp.coeFn_smul (1 / (n : ℝ))
    (∑ k, InnerProductSpace.rankOne ℝ (phi k) (phi k) f)
  have hrankAll : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ k,
      (InnerProductSpace.rankOne ℝ (phi k) (phi k) f) x =
        inner ℝ (phi k) f * phi k x := by
    rw [Filter.eventually_all]
    intro k
    filter_upwards [Lp.coeFn_smul (inner ℝ (phi k) f) (phi k)] with x hx
    simpa only [InnerProductSpace.rankOne_apply, Pi.smul_apply, smul_eq_mul] using hx
  have hphiAll : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ k, phi k x =
      outerFeature fixed updated k x := by
    rw [Filter.eventually_all]
    exact hphi
  filter_upwards [hsumCoe, hscaleCoe, hrankAll, hphiAll]
      with x hsum hscale hrankPoint hphiPoint
  rw [initializationPostFirstKickOutputFeatureCovariance]
  change ((1 / (n : ℝ)) • finiteRankL2EnergyOperator
    normalizedIntervalMeasure phi f) x = _
  unfold finiteRankL2EnergyOperator
  rw [sum_apply, hscale, Pi.smul_apply, hsum]
  rw [Finset.sum_apply]
  have hsumPoint :
      ∑ k, (InnerProductSpace.rankOne ℝ (phi k) (phi k) f) x =
        ∑ k, (∫ y, outerFeature fixed updated k y * f y
          ∂normalizedIntervalMeasure) * outerFeature fixed updated k x := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hrankPoint k, hphiPoint k, hinner k]
  rw [hsumPoint]
  simp_rw [← integral_mul_const]
  unfold postKickFixedCurveEmpiricalCovarianceKernel
  rw [← integral_finsetSum]
  · simp only [smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [fixed, updated]
    simp_rw [initializationPostFirstKick_outerFeature_eq_fixedCurveRow]
    unfold postKickFixedCurveCovarianceRow
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro k _
    exact ((outerFeature_memLpTwo fixed updated k).integrable_mul
      (Lp.memLp f)).mul_const _

/-- The literal empirical-minus-population action is represented by the
fixed-curve covariance-kernel deviation. -/
theorem initializationPostFirstKick_empirical_sub_population_coeFn_ae
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    (initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)) f
      =ᵐ[normalizedIntervalMeasure]
      fun x ↦ ∫ y,
        postKickFixedCurveCovarianceKernelDeviation
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
          (initializationOuterFeatureMatrix n r z) x y * f y
        ∂normalizedIntervalMeasure := by
  filter_upwards
    [Lp.coeFn_sub
      (initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z f)
      (postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) f),
     initializationPostFirstKickOutputFeatureCovariance_coeFn_ae hn target expansion z f,
     postKickPopulationGaussianCovarianceOperator_coeFn_ae hr
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) f]
      with x hsub hemp hpop
  have hempInt : Integrable (fun y ↦
      postKickFixedCurveEmpiricalCovarianceKernel
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationOuterFeatureMatrix n r z) x y * f y)
      normalizedIntervalMeasure := by
    have hkernel : MemLp (postKickFixedCurveEmpiricalCovarianceKernel
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationOuterFeatureMatrix n r z) x) 2 normalizedIntervalMeasure := by
      apply MemLp.of_bound
        (measurable_postKickFixedCurveEmpiricalCovarianceKernel_section
          _ _ x).aestronglyMeasurable 1
      filter_upwards with y
      rw [Real.norm_eq_abs]
      exact abs_postKickFixedCurveEmpiricalCovarianceKernel_le_one hn _ _ x y
    exact hkernel.integrable_mul (Lp.memLp f)
  have hpopKernel : MemLp (postKickPopulationGaussianCovarianceKernel r
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) x) 2
      normalizedIntervalMeasure := by
    apply MemLp.of_bound
      (measurable_postKickPopulationGaussianCovarianceKernel_section _ x).aestronglyMeasurable
      (1 / 2)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg
      (postKickPopulationGaussianCovarianceKernel_nonneg _ _ _ _)]
    exact postKickPopulationGaussianCovarianceKernel_le_half hr _ _ _
  have hpopInt : Integrable (fun y ↦
      postKickPopulationGaussianCovarianceKernel r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) x y * f y)
      normalizedIntervalMeasure := hpopKernel.integrable_mul (Lp.memLp f)
  rw [sub_apply, hsub, Pi.sub_apply, hemp, hpop]
  unfold postKickPopulationGaussianCovarianceL2Action
    postKickFixedCurveCovarianceKernelDeviation
  rw [← integral_sub hempInt hpopInt]
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- A uniform literal fixed-curve kernel deviation controls the initialized
empirical/population operator discrepancy. -/
theorem norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (hdeviation : ∀ x y,
      |postKickFixedCurveCovarianceKernelDeviation
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationOuterFeatureMatrix n r z) x y| ≤ epsilon) :
    ‖initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ epsilon := by
  apply norm_sub_le_of_uniform_kernel_bound _ _
    (postKickFixedCurveCovarianceKernelDeviation
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      (initializationOuterFeatureMatrix n r z)) hepsilon
  · intro x
    exact ((measurable_postKickFixedCurveEmpiricalCovarianceKernel_section
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      (initializationOuterFeatureMatrix n r z) x).sub
        (measurable_postKickPopulationGaussianCovarianceKernel_section _ x)).aestronglyMeasurable
  · exact hdeviation
  · exact initializationPostFirstKick_empirical_sub_population_coeFn_ae
      hn hr target expansion z

/-- It is enough to control the empirical/population kernel on the physical
source square, since normalized source `L²` is supported on `[-1,1]`. -/
theorem norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_on_sourceIcc
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (hdeviation : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickFixedCurveCovarianceKernelDeviation
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationOuterFeatureMatrix n r z) x y| ≤ epsilon) :
    ‖initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ epsilon := by
  apply norm_sub_le_of_uniform_kernel_bound_on_sourceIcc _ _
    (postKickFixedCurveCovarianceKernelDeviation
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      (initializationOuterFeatureMatrix n r z)) hepsilon
  · intro x
    exact ((measurable_postKickFixedCurveEmpiricalCovarianceKernel_section
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      (initializationOuterFeatureMatrix n r z) x).sub
        (measurable_postKickPopulationGaussianCovarianceKernel_section _ x)).aestronglyMeasurable
  · exact hdeviation
  · exact initializationPostFirstKick_empirical_sub_population_coeFn_ae
      hn hr target expansion z

end

end MMNNTrain
