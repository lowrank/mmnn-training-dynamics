import MMNNTrain.Model.Operators.L2TangentSpace
import MMNNTrain.Model.Calculus.PopulationLossLineCalculus

/-!
# Directional loss regularity from Jacobian and network-Hessian bounds

This file isolates the loss-Hessian assembly used in the manuscript's
regularity-ball proposition.  The residual is controlled in its natural
normalized `L²` norm, rather than by a pointwise full-entry envelope.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the normalized source interval, the `L¹` norm of a continuous residual
is at most the square root of twice its population loss. -/
theorem integral_abs_residual_le_sqrt_two_mul_populationLoss
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    ∫ x, |residual fixed parameters target x| ∂normalizedIntervalMeasure ≤
      Real.sqrt (2 * populationLoss fixed parameters target) := by
  letI : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hf : MemLp (residual fixed parameters target) (ENNReal.ofReal 2)
      normalizedIntervalMeasure := by
    simpa using residualMemLpTwo fixed parameters htarget
  have hg : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
      normalizedIntervalMeasure := by
    simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2
      normalizedIntervalMeasure)
  have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
  have hsquare :
      ∫ x, |residual fixed parameters target x| ^ (2 : ℕ)
          ∂normalizedIntervalMeasure =
        2 * populationLoss fixed parameters target := by
    rw [← residualL2_inner_self_eq_two_populationLoss fixed parameters htarget,
      residualL2_inner_self_eq_populationNormSq fixed parameters htarget]
    unfold populationNormSq
    apply integral_congr_ae
    filter_upwards with x
    rw [sq_abs]
  simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two, hsquare,
    Real.sqrt_eq_rpow, one_div, integral_const, normalizedIntervalMeasure_univ,
    Measure.real, ENNReal.toReal_one, one_smul, one_pow, Real.one_rpow] using hholder

/-- The manuscript loss-Hessian identity in directional form.  An `L²`
Jacobian-energy bound and pointwise network-Hessian bound assemble with the current
loss bound to give `J² + 2 √E Hf` times the squared direction norm. -/
theorem populationLossLineSecondVariationAlong_le_of_jacobianEnergy_networkHessian
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (t E J Hf : ℝ)
    (hE : 0 ≤ E) (hJ : 0 ≤ J) (hHf : 0 ≤ Hf)
    (hloss : populationLoss fixed (parameterPerturb parameters direction t) target ≤ 2 * E)
    (hfirstEnergy : ∫ x, networkFirstVariationAlong fixed parameters direction t x ^ 2
        ∂normalizedIntervalMeasure ≤ J ^ 2 * trainableNormSq direction)
    (hsecond : ∀ x, |networkSecondVariationAlong fixed parameters direction t x| ≤
      Hf * trainableNormSq direction) :
    populationLossLineSecondVariationAlong fixed parameters direction target t ≤
      (J ^ 2 + 2 * Real.sqrt E * Hf) * trainableNormSq direction := by
  let q := trainableNormSq direction
  let current := parameterPerturb parameters direction t
  have hq : 0 ≤ q := trainableNormSq_nonneg direction
  have hsecondProduct (x : ℝ) :
      residual fixed current target x *
          networkSecondVariationAlong fixed parameters direction t x ≤
        |residual fixed current target x| * (Hf * q) := by
    calc
      residual fixed current target x *
          networkSecondVariationAlong fixed parameters direction t x ≤
          |residual fixed current target x *
            networkSecondVariationAlong fixed parameters direction t x| := le_abs_self _
      _ = |residual fixed current target x| *
          |networkSecondVariationAlong fixed parameters direction t x| := abs_mul _ _
      _ ≤ |residual fixed current target x| * (Hf * q) :=
        mul_le_mul_of_nonneg_left (by simpa only [q] using hsecond x) (abs_nonneg _)
  have hintegrand : Integrable (fun x ↦
      networkFirstVariationAlong fixed parameters direction t x ^ 2 +
        residual fixed current target x *
          networkSecondVariationAlong fixed parameters direction t x)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    have hsecondContinuous : Continuous (fun x ↦
        networkSecondVariationAlong fixed parameters direction t x) := by
      simpa only [Function.comp_def, id_eq] using
        (continuous_networkSecondVariationAlong_joint fixed parameters direction).comp
          (continuous_const.prodMk continuous_id)
    exact ((continuous_networkFirstVariationAlong fixed parameters direction t).pow 2).add
      ((continuous_residual fixed current htarget).mul hsecondContinuous) |>.integrableOn_Icc
        |>.smul_measure (by norm_num)
  have hmajorant : Integrable (fun x ↦
      networkFirstVariationAlong fixed parameters direction t x ^ 2 +
        |residual fixed current target x| * (Hf * q))
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact ((continuous_networkFirstVariationAlong fixed parameters direction t).pow 2 |>.add
      ((continuous_residual fixed current htarget).abs.mul continuous_const)).integrableOn_Icc
        |>.smul_measure (by norm_num)
  have hpoint (x : ℝ) :
      networkFirstVariationAlong fixed parameters direction t x ^ 2 +
          residual fixed current target x *
            networkSecondVariationAlong fixed parameters direction t x ≤
        networkFirstVariationAlong fixed parameters direction t x ^ 2 +
          |residual fixed current target x| * (Hf * q) :=
    add_le_add le_rfl (hsecondProduct x)
  have hresidualL1 :
      ∫ x, |residual fixed current target x| ∂normalizedIntervalMeasure ≤
        2 * Real.sqrt E := by
    have hbase := integral_abs_residual_le_sqrt_two_mul_populationLoss
      fixed current htarget
    have hsqrt : Real.sqrt (2 * populationLoss fixed current target) ≤
        Real.sqrt (4 * E) := by
      apply Real.sqrt_le_sqrt
      linarith
    have hsqrtFour : Real.sqrt (4 * E) = 2 * Real.sqrt E := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
      norm_num
    exact hbase.trans (hsqrt.trans_eq hsqrtFour)
  have hfirstIntegrable : Integrable (fun x ↦
      networkFirstVariationAlong fixed parameters direction t x ^ 2)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (continuous_networkFirstVariationAlong fixed parameters direction t).pow 2
      |>.integrableOn_Icc |>.smul_measure (by norm_num)
  have hresidualIntegrable : Integrable (fun x ↦
      |residual fixed current target x| * (Hf * q)) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact ((continuous_residual fixed current htarget).abs.mul continuous_const).integrableOn_Icc
      |>.smul_measure (by norm_num)
  unfold populationLossLineSecondVariationAlong
  change (∫ x, networkFirstVariationAlong fixed parameters direction t x ^ 2 +
      residual fixed current target x *
        networkSecondVariationAlong fixed parameters direction t x
      ∂normalizedIntervalMeasure) ≤ _
  calc
    (∫ x, networkFirstVariationAlong fixed parameters direction t x ^ 2 +
        residual fixed current target x *
          networkSecondVariationAlong fixed parameters direction t x
        ∂normalizedIntervalMeasure) ≤
        ∫ x, networkFirstVariationAlong fixed parameters direction t x ^ 2 +
          |residual fixed current target x| * (Hf * q)
          ∂normalizedIntervalMeasure := integral_mono hintegrand hmajorant hpoint
    _ = (∫ x, networkFirstVariationAlong fixed parameters direction t x ^ 2
          ∂normalizedIntervalMeasure) +
        (∫ x, |residual fixed current target x| ∂normalizedIntervalMeasure) *
          (Hf * q) := by
      rw [integral_add hfirstIntegrable hresidualIntegrable]
      rw [← integral_mul_const]
    _ ≤ J ^ 2 * q +
        (∫ x, |residual fixed current target x| ∂normalizedIntervalMeasure) *
          (Hf * q) := by
      exact add_le_add (by simpa only [q] using hfirstEnergy) le_rfl
    _ ≤ J ^ 2 * q + (2 * Real.sqrt E) * (Hf * q) := by
      exact add_le_add_right
        (mul_le_mul_of_nonneg_right hresidualL1 (mul_nonneg hHf hq)) _
    _ = (J ^ 2 + 2 * Real.sqrt E * Hf) * trainableNormSq direction := by
      dsimp only [q]
      ring

/-- The same Jacobian and network-Hessian controls bound the absolute
population-loss second variation. This is the operator-norm form used by the
paper's spatial-shell certificate. -/
theorem abs_populationLossLineSecondVariationAlong_le_of_jacobianEnergy_networkHessian
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (t E J Hf : ℝ)
    (hE : 0 ≤ E) (hJ : 0 ≤ J) (hHf : 0 ≤ Hf)
    (hloss : populationLoss fixed (parameterPerturb parameters direction t) target ≤ 2 * E)
    (hfirstEnergy : ∫ x, networkFirstVariationAlong fixed parameters direction t x ^ 2
        ∂normalizedIntervalMeasure ≤ J ^ 2 * trainableNormSq direction)
    (hsecond : ∀ x, |networkSecondVariationAlong fixed parameters direction t x| ≤
      Hf * trainableNormSq direction) :
    |populationLossLineSecondVariationAlong fixed parameters direction target t| ≤
      (J ^ 2 + 2 * Real.sqrt E * Hf) * trainableNormSq direction := by
  let q := trainableNormSq direction
  let current := parameterPerturb parameters direction t
  have hq : 0 ≤ q := trainableNormSq_nonneg direction
  have hresidualL1 :
      ∫ x, |residual fixed current target x| ∂normalizedIntervalMeasure ≤
        2 * Real.sqrt E := by
    have hbase := integral_abs_residual_le_sqrt_two_mul_populationLoss
      fixed current htarget
    have hsqrt : Real.sqrt (2 * populationLoss fixed current target) ≤
        Real.sqrt (4 * E) := by
      apply Real.sqrt_le_sqrt
      linarith
    have hsqrtFour : Real.sqrt (4 * E) = 2 * Real.sqrt E := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
      norm_num
    exact hbase.trans (hsqrt.trans_eq hsqrtFour)
  have hintegrand : Integrable (fun x ↦
      networkFirstVariationAlong fixed parameters direction t x ^ 2 +
        residual fixed current target x *
          networkSecondVariationAlong fixed parameters direction t x)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    have hsecondContinuous : Continuous (fun x ↦
        networkSecondVariationAlong fixed parameters direction t x) := by
      simpa only [Function.comp_def, id_eq] using
        (continuous_networkSecondVariationAlong_joint fixed parameters direction).comp
          (continuous_const.prodMk continuous_id)
    exact ((continuous_networkFirstVariationAlong fixed parameters direction t).pow 2).add
      ((continuous_residual fixed current htarget).mul hsecondContinuous) |>.integrableOn_Icc
        |>.smul_measure (by norm_num)
  have hlowerIntegrable : Integrable (fun x ↦
      -(Hf * q) * |residual fixed current target x|) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (continuous_const.mul (continuous_residual fixed current htarget).abs)
      |>.integrableOn_Icc |>.smul_measure (by norm_num)
  have hpoint (x : ℝ) :
      -(Hf * q) * |residual fixed current target x| ≤
        networkFirstVariationAlong fixed parameters direction t x ^ 2 +
          residual fixed current target x *
            networkSecondVariationAlong fixed parameters direction t x := by
    have hproduct :
        |residual fixed current target x *
            networkSecondVariationAlong fixed parameters direction t x| ≤
          |residual fixed current target x| * (Hf * q) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [q] using hsecond x)
        (abs_nonneg _)
    have hproductLower := (abs_le.mp hproduct).1
    have hresidualLower :
        -(Hf * q) * |residual fixed current target x| ≤
          residual fixed current target x *
            networkSecondVariationAlong fixed parameters direction t x := by
      calc
        -(Hf * q) * |residual fixed current target x| =
            -(|residual fixed current target x| * (Hf * q)) := by ring
        _ ≤ -|residual fixed current target x *
              networkSecondVariationAlong fixed parameters direction t x| := by
          linarith
        _ ≤ residual fixed current target x *
            networkSecondVariationAlong fixed parameters direction t x := neg_abs_le _
    linarith [sq_nonneg (networkFirstVariationAlong fixed parameters direction t x)]
  have hlowerIntegral := integral_mono hlowerIntegrable hintegrand hpoint
  have hlowerIntegralEq :
      (∫ x, -(Hf * q) * |residual fixed current target x|
        ∂normalizedIntervalMeasure) =
        -(Hf * q) *
          (∫ x, |residual fixed current target x| ∂normalizedIntervalMeasure) := by
    rw [integral_const_mul]
  have hlower :
      -(2 * Real.sqrt E * Hf) * q ≤
        populationLossLineSecondVariationAlong fixed parameters direction target t := by
    have hfactor : 0 ≤ Hf * q := mul_nonneg hHf hq
    have hresidual := mul_le_mul_of_nonneg_right hresidualL1 hfactor
    have hresidual' :
        (Hf * q) * (∫ x, |residual fixed current target x|
          ∂normalizedIntervalMeasure) ≤
          (Hf * q) * (2 * Real.sqrt E) := by
      nlinarith [hresidual]
    calc
      -(2 * Real.sqrt E * Hf) * q = -(Hf * q) * (2 * Real.sqrt E) := by ring
      _ ≤ -(Hf * q) *
          (∫ x, |residual fixed current target x| ∂normalizedIntervalMeasure) := by
        nlinarith [hresidual']
      _ = ∫ x, -(Hf * q) * |residual fixed current target x|
            ∂normalizedIntervalMeasure := hlowerIntegralEq.symm
      _ ≤ ∫ x,
          networkFirstVariationAlong fixed parameters direction t x ^ 2 +
            residual fixed current target x *
              networkSecondVariationAlong fixed parameters direction t x
            ∂normalizedIntervalMeasure := hlowerIntegral
      _ = populationLossLineSecondVariationAlong fixed parameters direction target t := rfl
  have hupper := populationLossLineSecondVariationAlong_le_of_jacobianEnergy_networkHessian
    fixed parameters direction htarget t E J Hf hE hJ hHf hloss hfirstEnergy hsecond
  rw [abs_le]
  constructor
  · calc
      -((J ^ 2 + 2 * Real.sqrt E * Hf) * q) ≤ -(2 * Real.sqrt E * Hf) * q := by
        nlinarith [mul_nonneg (sq_nonneg J) hq]
      _ ≤ populationLossLineSecondVariationAlong fixed parameters direction target t := hlower
  · exact hupper

/-- Squared `L²` operator-norm formulation of a Jacobian bound at one
trainable parameter. -/
def NetworkJacobianEnergyBound {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (J : ℝ) : Prop :=
  ∀ direction, populationNormSq (networkFirstVariation fixed parameters direction) ≤
    J ^ 2 * trainableNormSq direction

/-- Pointwise operator-norm formulation of the network Hessian at one
trainable parameter. -/
def PointwiseNetworkHessianBound {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (Hf : ℝ) : Prop :=
  ∀ direction x, |networkSecondVariationAlong fixed parameters direction 0 x| ≤
    Hf * trainableNormSq direction

/-- The Jacobian-energy and pointwise network-Hessian estimates hold throughout one genuine
Euclidean/Frobenius trainable ball. -/
def NetworkRegularityOnTrainableBall {n r : ℕ}
    (fixed : FixedParameters n r) (center : TrainableParameters n r)
    (radius J Hf : ℝ) : Prop :=
  ∀ parameters, trainableEuclideanDistance center parameters ≤ radius →
    NetworkJacobianEnergyBound fixed parameters J ∧
      PointwiseNetworkHessianBound fixed parameters Hf

/-- The manuscript's loss-Hessian envelope assembled from the radius-ball
Jacobian and network-Hessian envelopes. -/
def populationLossDirectionalRegularityBound (E J Hf : ℝ) : ℝ :=
  J ^ 2 + 2 * Real.sqrt E * Hf

/-- The assembled loss-Hessian envelope is nonnegative for nonnegative
network-Hessian envelope. -/
theorem populationLossDirectionalRegularityBound_nonneg
    (E J Hf : ℝ) (hHf : 0 ≤ Hf) :
    0 ≤ populationLossDirectionalRegularityBound E J Hf := by
  unfold populationLossDirectionalRegularityBound
  positivity

/-- Ball-uniform pointwise Jacobian and network-Hessian estimates imply the
manuscript's directional loss-Hessian estimate at every affine-line point
which remains in that ball. -/
theorem populationLossLineSecondVariationAlong_le_of_mem_regularityBall
    {n r : ℕ} (fixed : FixedParameters n r) (center parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target)
    (radius E J Hf t : ℝ) (hE : 0 ≤ E) (hJ : 0 ≤ J) (hHf : 0 ≤ Hf)
    (hregularity : NetworkRegularityOnTrainableBall fixed center radius J Hf)
    (hball : trainableEuclideanDistance center
      (parameterPerturb parameters direction t) ≤ radius)
    (hloss : populationLoss fixed (parameterPerturb parameters direction t) target ≤ 2 * E) :
    populationLossLineSecondVariationAlong fixed parameters direction target t ≤
      (J ^ 2 + 2 * Real.sqrt E * Hf) * trainableNormSq direction := by
  have hreg := hregularity (parameterPerturb parameters direction t) hball
  apply populationLossLineSecondVariationAlong_le_of_jacobianEnergy_networkHessian
    fixed parameters direction htarget t E J Hf hE hJ hHf hloss
  · simpa only [NetworkJacobianEnergyBound, populationNormSq,
      networkFirstVariationAlong, networkFirstVariation] using hreg.1 direction
  · intro x
    simpa only [PointwiseNetworkHessianBound, networkSecondVariationAlong,
      parameterPerturb_zero] using hreg.2 direction x

/-- Uniform ball membership and the stopped loss bound along a time set
produce the directional regularity premise consumed by the stopped-region
descent certificate. -/
theorem populationLossLineSecondVariationAlong_le_on_regularityBall
    {n r : ℕ} (fixed : FixedParameters n r) (center parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (timeSet : Set ℝ)
    (radius E J Hf : ℝ) (hE : 0 ≤ E) (hJ : 0 ≤ J) (hHf : 0 ≤ Hf)
    (hregularity : NetworkRegularityOnTrainableBall fixed center radius J Hf)
    (hball : ∀ t ∈ timeSet,
      trainableEuclideanDistance center (parameterPerturb parameters direction t) ≤ radius)
    (hloss : ∀ t ∈ timeSet,
      populationLoss fixed (parameterPerturb parameters direction t) target ≤ 2 * E) :
    ∀ t ∈ timeSet,
      populationLossLineSecondVariationAlong fixed parameters direction target t ≤
        populationLossDirectionalRegularityBound E J Hf * trainableNormSq direction := by
  intro t ht
  simpa only [populationLossDirectionalRegularityBound] using
    populationLossLineSecondVariationAlong_le_of_mem_regularityBall
      fixed center parameters direction htarget radius E J Hf t hE hJ hHf hregularity
        (hball t ht) (hloss t ht)

end

end MMNNTrain
