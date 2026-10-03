import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergy
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowsFiberIndependence
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowParametricGaussianPhase
import MMNNTrain.Initialization.ProbabilityBounds.InitializationSignedQuadraticGaussianChernoff
import Mathlib.Tactic

/-!
# Fixed-direction chi-square concentration for outer-weight projections

For a deterministic unit direction, the projected outer rows are independent
centered Gaussians with variance `(3r)⁻¹`. Their square-sum Laplace transform
gives a tail at scale `n / r + log(1 / δ) / r` without a covering argument.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The vector of projections of initialized outer rows onto `w`. -/
def initializationOuterWeightProjectedRowVector (n r : ℕ)
    (w : Fin r → ℝ) (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ :=
  fun l ↦ outerWeightRowLinearFunctional r w (initializationOuterWeightRowVector n r l z)

/-- Deterministic row projections preserve independence across output rows. -/
theorem initializationOuterWeightProjectedRowVector_iIndepFun
    (n r : ℕ) (w : Fin r → ℝ) :
    iIndepFun (fun l z ↦ initializationOuterWeightProjectedRowVector n r w z l)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_outerWeightRowVector_iIndepFun n r).comp
    (fun _ row ↦ outerWeightRowLinearFunctional r w row)
    (fun _ ↦ measurable_outerWeightRowLinearFunctional r w)

/-- A unit-direction projection of one initialized outer row has Gaussian
law `N(0, (3r)⁻¹)`. -/
theorem initializationOuterWeightProjectedRowVector_coordinate_hasLaw
    (n r : ℕ) (hr : r ≠ 0) (w : Fin r → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) (l : Fin n) :
    HasLaw (fun z : InitializationCoordinate n r → ℝ ↦
      initializationOuterWeightProjectedRowVector n r w z l)
      (gaussianReal 0 (outerWeightVariance r))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    ∑ i, w i * z (.outerWeight l i)
  have hgaussian := initialization_outerWeight_row_weighted_hasGaussianLaw n r l w
  have hmean := initialization_outerWeight_row_weighted_mean n r l w
  have hvariance := initialization_outerWeight_row_weighted_variance n r l w
  have hvariance' : Var[X; μ] = (outerWeightVariance r : ℝ) := by
    dsimp only [X, μ]
    rw [hvariance, hw, mul_one]
  have htoNNReal : (outerWeightVariance r : ℝ).toNNReal = outerWeightVariance r := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ NNReal.zero_le_coe]
  have hmap : μ.map X = gaussianReal 0 (outerWeightVariance r) := by
    rw [hgaussian.map_eq_gaussianReal, hmean, hvariance', htoNNReal]
  have hXmeas : Measurable X := by
    dsimp only [X]
    exact Finset.measurable_sum (Finset.univ : Finset (Fin r)) fun i _ ↦
      measurable_const.mul
        (measurable_pi_apply (InitializationCoordinate.outerWeight l i))
  refine ⟨hXmeas.aemeasurable, ?_⟩
  simpa only [X, μ, initializationOuterWeightProjectedRowVector,
    outerWeightRowLinearFunctional, initializationOuterWeightRowVector] using hmap

/-- The projected-row vector has the product law of its one-dimensional
Gaussian coordinates. -/
theorem initializationOuterWeightProjectedRowVector_hasLaw_pi
    (n r : ℕ) (hr : r ≠ 0) (w : Fin r → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) :
    HasLaw (initializationOuterWeightProjectedRowVector n r w)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (outerWeightVariance r))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initializationOuterWeightProjectedRowVector_iIndepFun n r w).hasLaw_pi
    (fun l ↦ initializationOuterWeightProjectedRowVector_coordinate_hasLaw
      n r hr w hw l)

private theorem initializationOuterWeightProjectedEnergy_coordinate_integrable
    (n r : ℕ) (hr : r ≠ 0) (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1)
    (c : ℝ) (hcv : c * (outerWeightVariance r : ℝ) < 1) (l : Fin n) :
    Integrable (fun z : InitializationCoordinate n r → ℝ ↦
      Real.exp (c *
        (initializationOuterWeightProjectedRowVector n r w z l) ^ 2 / 2))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hlaw := initializationOuterWeightProjectedRowVector_coordinate_hasLaw
    n r hr w hw l
  have hGaussianIntegral : Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2 / 2))
      (gaussianReal 0 (outerWeightVariance r)) :=
    integrable_exp_signed_mul_sq_div_two_gaussianReal_zero c
      (outerWeightVariance r) hcv
  rw [← hlaw.map_eq] at hGaussianIntegral
  have hcomp := (integrable_map_measure hGaussianIntegral.aestronglyMeasurable
    hlaw.aemeasurable).mp hGaussianIntegral
  exact hcomp

/-- Exact chi-square Laplace transform for projected outer-row energy. -/
theorem initializationOuterWeightProjectedEnergy_integral_exp_div_two
    (n r : ℕ) (hr : r ≠ 0) (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1)
    (c : ℝ) (hcv : c * (outerWeightVariance r : ℝ) < 1) :
    ∫ z, Real.exp
      (c * initializationOuterWeightProjectedEnergy n r w z / 2)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ n := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun l z ↦ initializationOuterWeightProjectedRowVector n r w z l
  let Q : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun l z ↦ c * (X l z) ^ 2 / 2
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initializationOuterWeightProjectedRowVector_iIndepFun n r w
  have hXmeas (l : Fin n) : Measurable (X l) := by
    exact (measurable_outerWeightRowLinearFunctional r w).comp
      (measurable_initializationOuterWeightRowVector n r l)
  have hQ : iIndepFun Q μ :=
    hX.comp (fun _ x ↦ c * x ^ 2 / 2) (fun _ ↦ by fun_prop)
  have hQmeas (l : Fin n) : Measurable (Q l) := by
    dsimp only [Q]
    exact measurable_const.mul ((hXmeas l).pow_const 2) |>.div_const 2
  have henergy_eq (z : InitializationCoordinate n r → ℝ) :
      initializationOuterWeightProjectedEnergy n r w z =
        ∑ l, (initializationOuterWeightProjectedRowVector n r w z l) ^ 2 := by
    rfl
  have hQsum (z : InitializationCoordinate n r → ℝ) :
      ∑ l, Q l z = c * initializationOuterWeightProjectedEnergy n r w z / 2 := by
    dsimp only [Q, X]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← henergy_eq z]
  have hY : iIndepFun (fun l z ↦ Real.exp (Q l z)) μ :=
    hQ.comp (fun _ x ↦ Real.exp x) (fun _ ↦ by fun_prop)
  have hYmeas (l : Fin n) : AEStronglyMeasurable
      (fun z ↦ Real.exp (Q l z)) μ := by
    fun_prop
  have hcoordinateIntegral (l : Fin n) :
      ∫ z, Real.exp (Q l z) ∂μ =
        (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ := by
    have hlaw := initializationOuterWeightProjectedRowVector_coordinate_hasLaw
      n r hr w hw l
    have htransform : AEStronglyMeasurable
        (fun x : ℝ ↦ Real.exp (c * x ^ 2 / 2))
        (gaussianReal 0 (outerWeightVariance r)) := by
      fun_prop
    calc
      ∫ z, Real.exp (Q l z) ∂μ =
          ∫ x, Real.exp (c * x ^ 2 / 2)
            ∂gaussianReal 0 (outerWeightVariance r) := by
        simpa only [X, Q, μ, Function.comp_apply] using hlaw.integral_comp htransform
      _ = (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ :=
        integral_exp_signed_mul_sq_div_two_gaussianReal_zero c
          (outerWeightVariance r) hcv
  calc
    ∫ z, Real.exp (c * initializationOuterWeightProjectedEnergy n r w z / 2) ∂μ =
        ∫ z, ∏ l, Real.exp (Q l z) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← Real.exp_sum, hQsum]
    _ = ∏ l, ∫ z, Real.exp (Q l z) ∂μ :=
      hY.integral_fun_prod_eq_prod_integral hYmeas
    _ = (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ n := by
      simp_rw [hcoordinateIntegral]
      simp

/-- The exact exponential is integrable on the full chi-square domain. -/
theorem initializationOuterWeightProjectedEnergy_integrable_exp_div_two
    (n r : ℕ) (hr : r ≠ 0) (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1)
    (c : ℝ) (hcv : c * (outerWeightVariance r : ℝ) < 1) :
    Integrable (fun z ↦ Real.exp
      (c * initializationOuterWeightProjectedEnergy n r w z / 2))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun l z ↦ initializationOuterWeightProjectedRowVector n r w z l
  let Q : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun l z ↦ c * (X l z) ^ 2 / 2
  have hX : iIndepFun X μ := by
    simpa only [X, μ] using initializationOuterWeightProjectedRowVector_iIndepFun n r w
  have hXmeas (l : Fin n) : Measurable (X l) := by
    exact (measurable_outerWeightRowLinearFunctional r w).comp
      (measurable_initializationOuterWeightRowVector n r l)
  have hQ : iIndepFun Q μ :=
    hX.comp (fun _ x ↦ c * x ^ 2 / 2) (fun _ ↦ by fun_prop)
  have hQmeas (l : Fin n) : Measurable (Q l) := by
    dsimp only [Q]
    exact measurable_const.mul ((hXmeas l).pow_const 2) |>.div_const 2
  have henergy_eq (z : InitializationCoordinate n r → ℝ) :
      initializationOuterWeightProjectedEnergy n r w z =
        ∑ l, (initializationOuterWeightProjectedRowVector n r w z l) ^ 2 := by
    rfl
  have hcoordinate (l : Fin n) : Integrable (fun z ↦ Real.exp (Q l z)) μ := by
    have h := initializationOuterWeightProjectedEnergy_coordinate_integrable
      n r hr w hw c hcv l
    simpa only [Q, X, μ] using h
  have hsum := hQ.integrable_exp_mul_sum hQmeas (s := Finset.univ) (t := 1)
    (fun l _ ↦ by simpa using hcoordinate l)
  have hsum' : Integrable (fun z ↦ Real.exp (∑ l, Q l z)) μ := by
    simpa only [one_mul, Finset.sum_apply] using hsum
  have hQsum (z : InitializationCoordinate n r → ℝ) :
      ∑ l, Q l z = c * initializationOuterWeightProjectedEnergy n r w z / 2 := by
    dsimp only [Q, X]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← henergy_eq z]
  exact hsum'.congr (Filter.Eventually.of_forall fun z ↦ by
    exact congrArg Real.exp (hQsum z))

/-- Chernoff tail for the squared projected outer-row energy. -/
theorem initializationOuterWeightProjectedEnergy_measureReal_ge_chernoff
    (n r : ℕ) (hr : r ≠ 0) (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1)
    (threshold c : ℝ) (hc : 0 ≤ c)
    (hcv : c * (outerWeightVariance r : ℝ) < 1) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ initializationOuterWeightProjectedEnergy n r w z} ≤
      Real.exp (-(c * threshold / 2)) *
        (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ n := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    initializationOuterWeightProjectedEnergy n r w
  let s : ℝ := c / 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hkernel := initializationOuterWeightProjectedEnergy_integral_exp_div_two
    n r hr w hw c hcv
  have hkernelIntegrable := initializationOuterWeightProjectedEnergy_integrable_exp_div_two
    n r hr w hw c hcv
  have hkernelIntegrable' : Integrable (fun z ↦ Real.exp (s * energy z)) μ := by
    convert hkernelIntegrable using 1
    funext z
    dsimp [s, energy]
    ring
  have hmgf : mgf energy μ s =
      (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ n := by
    unfold mgf
    calc
      ∫ z, Real.exp (s * energy z) ∂μ =
          ∫ z, Real.exp (c * initializationOuterWeightProjectedEnergy n r w z / 2) ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        dsimp [s, energy]
        ring_nf
      _ = (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ n := hkernel
  change μ.real {z | threshold ≤ energy z} ≤ _
  calc
    μ.real {z | threshold ≤ energy z} ≤ Real.exp (-s * threshold) * mgf energy μ s :=
      measure_ge_le_exp_mul_mgf threshold hs hkernelIntegrable'
    _ = Real.exp (-(c * threshold / 2)) *
        (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ n := by
      rw [hmgf]
      congr 2
      dsimp [s]
      ring

#print axioms initializationOuterWeightProjectedRowVector_hasLaw_pi
#print axioms initializationOuterWeightProjectedEnergy_integral_exp_div_two
#print axioms initializationOuterWeightProjectedEnergy_integrable_exp_div_two
#print axioms initializationOuterWeightProjectedEnergy_measureReal_ge_chernoff

end

end MMNNTrain
