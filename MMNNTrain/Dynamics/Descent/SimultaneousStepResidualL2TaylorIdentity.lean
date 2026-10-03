import MMNNTrain.Model.Calculus.NetworkTargetL2Split
import MMNNTrain.Model.Calculus.VariationRegularity
import MMNNTrain.Model.Network.GradientInterface
import MMNNTrain.Model.Calculus.PopulationGradient
import MMNNTrain.Model.Operators.L2TangentCoordinateEnergy
import MMNNTrain.Model.Operators.NormalizedL2TangentOperator
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The actual simultaneous-step residual as a first variation plus remainder

This file identifies the exact `L²` residual update of the concrete four-block
simultaneous GD step.  The remainder is the literal nonlinear output error;
its quadratic estimate is a separate consequence of a segment Hessian bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The pointwise first variation belongs to normalized source `L²`. -/
theorem networkFirstVariation_memLpTwo {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) :
    MemLp (networkFirstVariation fixed parameters direction) 2 normalizedIntervalMeasure := by
    rw [memLp_two_iff_integrable_sq
      (continuous_networkFirstVariation fixed parameters direction).aestronglyMeasurable]
    rw [normalizedIntervalMeasure]
    exact ((continuous_networkFirstVariation fixed parameters direction).pow 2)
      |>.integrableOn_Icc |>.smul_measure (by norm_num)

/-- The first variation of the network output as an element of normalized
source `L²`. -/
def networkFirstVariationL2 {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (networkFirstVariation_memLpTwo fixed parameters direction).toLp
    (networkFirstVariation fixed parameters direction)

/-- The `L²` first variation agrees almost everywhere with the pointwise one. -/
theorem networkFirstVariationL2_coeFn_ae {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r) :
    networkFirstVariationL2 fixed parameters direction =ᵐ[normalizedIntervalMeasure]
      networkFirstVariation fixed parameters direction := by
  unfold networkFirstVariationL2
  exact (networkFirstVariation_memLpTwo fixed parameters direction).coeFn_toLp

/-- The literal nonlinear output remainder after updating all four trainable
blocks with one common learning rate. -/
def simultaneousStepNetworkTaylorRemainderL2 {n r : ℕ}
    (fixed : FixedParameters n r) (parameters gradient : TrainableParameters n r)
    (eta : ℝ) : Lp ℝ 2 normalizedIntervalMeasure :=
  networkL2 fixed (simultaneousStep parameters gradient eta) -
    networkL2 fixed parameters + eta • networkFirstVariationL2 fixed parameters gradient

/-- Pointwise representative of the literal simultaneous-step output error. -/
def simultaneousStepNetworkTaylorRemainder {n r : ℕ}
    (fixed : FixedParameters n r) (parameters gradient : TrainableParameters n r)
    (eta x : ℝ) : ℝ :=
  network fixed (simultaneousStep parameters gradient eta) x -
    network fixed parameters x + eta * networkFirstVariation fixed parameters gradient x

/-- The named `L²` remainder agrees with the actual pointwise error. -/
theorem simultaneousStepNetworkTaylorRemainderL2_coeFn_ae
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters gradient : TrainableParameters n r) (eta : ℝ) :
    simultaneousStepNetworkTaylorRemainderL2 fixed parameters gradient eta
      =ᵐ[normalizedIntervalMeasure]
        simultaneousStepNetworkTaylorRemainder fixed parameters gradient eta := by
  unfold simultaneousStepNetworkTaylorRemainderL2
    simultaneousStepNetworkTaylorRemainder
  filter_upwards [Lp.coeFn_add
      (networkL2 fixed (simultaneousStep parameters gradient eta) - networkL2 fixed parameters)
      (eta • networkFirstVariationL2 fixed parameters gradient),
    Lp.coeFn_sub (networkL2 fixed (simultaneousStep parameters gradient eta))
      (networkL2 fixed parameters),
    Lp.coeFn_smul eta (networkFirstVariationL2 fixed parameters gradient),
    networkL2_coeFn_ae fixed (simultaneousStep parameters gradient eta),
    networkL2_coeFn_ae fixed parameters,
    networkFirstVariationL2_coeFn_ae fixed parameters gradient] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁]
  simp only [Pi.add_apply]
  rw [h₂, h₃]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h₄, h₅, h₆]

/-- A pointwise Taylor allowance transfers to normalized-source `L²` with
no volume factor, since the source measure has mass one. -/
theorem norm_simultaneousStepNetworkTaylorRemainderL2_le_of_pointwise
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters gradient : TrainableParameters n r) (eta bound : ℝ)
    (hbound : 0 ≤ bound)
    (hpoint : ∀ x, |simultaneousStepNetworkTaylorRemainder
      fixed parameters gradient eta x| ≤ bound) :
    ‖simultaneousStepNetworkTaylorRemainderL2 fixed parameters gradient eta‖ ≤
      bound := by
  let f := simultaneousStepNetworkTaylorRemainderL2 fixed parameters gradient eta
  have hae : ∀ᵐ x ∂normalizedIntervalMeasure, |(f : ℝ → ℝ) x| ≤ bound := by
    filter_upwards [simultaneousStepNetworkTaylorRemainderL2_coeFn_ae
      fixed parameters gradient eta] with x hx
    rw [hx]
    exact hpoint x
  have hmajor := eLpNorm_le_of_ae_bound (p := (2 : ENNReal))
    (μ := normalizedIntervalMeasure) (f := (f : ℝ → ℝ)) hae
  rw [Lp.norm_def]
  have hright :
      (normalizedIntervalMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ *
        ENNReal.ofReal bound).toReal = bound := by
    rw [normalizedIntervalMeasure_univ]
    simp [ENNReal.toReal_ofReal hbound]
  rw [← hright]
  exact (ENNReal.toReal_le_toReal (Lp.memLp f).eLpNorm_ne_top (by
    rw [normalizedIntervalMeasure_univ]
    simp)).mpr hmajor

/-- The concrete population-gradient first variation is the unnormalized
finite-rank tangent-operator action on the current residual. -/
theorem networkFirstVariationL2_populationGradient_eq_width_smul_tangentOperator
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : RealTrigPolynomial)
    (hn : n ≠ 0) :
    networkFirstVariationL2 fixed parameters
        (populationGradient fixed parameters target.eval) =
      (n : ℝ) • normalizedL2TangentOperator fixed parameters
        (residualL2 fixed parameters target.continuous_eval) := by
  let e := residualL2 fixed parameters target.continuous_eval
  let phi : TangentCoordinate n r → Lp ℝ 2 normalizedIntervalMeasure :=
    tangentCoordinateFeatureL2 fixed parameters
  let gradient := populationGradient fixed parameters target.eval
  have hwidth : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hcoord (c : TangentCoordinate n r) :
      inner ℝ (phi c) e = tangentFeatureCoordinateValue gradient c := by
    rw [inner_tangentCoordinateFeatureL2_residualL2_eq_integral
      fixed parameters target.continuous_eval]
    cases c <;> rfl
  have hpoint (x : ℝ) :
      (∑ c, tangentFeatureCoordinateValue gradient c *
        tangentCoordinateFeature fixed parameters c x) =
      networkFirstVariation fixed parameters gradient x := by
    rw [networkFirstVariation_eq_trainableInner, sum_tangentCoordinate_expand]
    simp only [tangentFeatureCoordinateValue, tangentCoordinateFeature, trainableInner]
    simp [mul_comm]
  rw [Lp.ext_iff]
  have hsumCoe := Lp.coeFn_finsetSum Finset.univ
    (fun c ↦ (inner ℝ (phi c) e) • phi c)
  have hscaleCoe := Lp.coeFn_smul (n : ℝ)
    (normalizedL2TangentOperator fixed parameters e)
  have hnormScale := Lp.coeFn_smul (1 / (n : ℝ))
    (∑ c, (inner ℝ (phi c) e) • phi c)
  have hphiAll : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ c,
      phi c x = tangentCoordinateFeature fixed parameters c x := by
    rw [Filter.eventually_all]
    intro c
    exact tangentCoordinateFeatureL2_coeFn_ae fixed parameters c
  have htermAll : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ c,
      ((inner ℝ (phi c) e) • phi c) x =
        inner ℝ (phi c) e * phi c x := by
    rw [Filter.eventually_all]
    intro c
    filter_upwards [Lp.coeFn_smul (inner ℝ (phi c) e) (phi c)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [networkFirstVariationL2_coeFn_ae fixed parameters gradient,
    hscaleCoe, hnormScale, hsumCoe, hphiAll, htermAll]
      with x hvariation hscale hnormScalePoint hsum hphi hterm
  rw [hvariation, hscale]
  rw [normalizedL2TangentOperator_apply]
  rw [Pi.smul_apply, hnormScalePoint, Pi.smul_apply]
  simp only [smul_eq_mul]
  have hcancel : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  rw [← mul_assoc, hcancel, one_mul]
  rw [hsum, Finset.sum_apply]
  simp_rw [hterm, hphi, hcoord]
  exact (hpoint x).symm

/-- Exact `L²` output update for the literal simultaneous step. -/
theorem networkL2_simultaneousStep_eq_firstVariation_add_remainder
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters gradient : TrainableParameters n r) (eta : ℝ) :
    networkL2 fixed (simultaneousStep parameters gradient eta) =
      networkL2 fixed parameters - eta •
        networkFirstVariationL2 fixed parameters gradient +
          simultaneousStepNetworkTaylorRemainderL2 fixed parameters gradient eta := by
  unfold simultaneousStepNetworkTaylorRemainderL2
  module

/-- Exact normalized-source residual recursion at the actual population GD
step.  The target cancels, so its value does not enter the Taylor remainder. -/
theorem residualL2_populationGradientStep_eq_firstVariation_add_remainder
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : RealTrigPolynomial) (eta : ℝ) :
    residualL2 fixed
        (simultaneousStep parameters (populationGradient fixed parameters target.eval) eta)
        target.continuous_eval =
      residualL2 fixed parameters target.continuous_eval - eta •
        networkFirstVariationL2 fixed parameters
          (populationGradient fixed parameters target.eval) +
          simultaneousStepNetworkTaylorRemainderL2 fixed parameters
            (populationGradient fixed parameters target.eval) eta := by
  rw [residualL2_eq_networkL2_sub_evalL2,
    residualL2_eq_networkL2_sub_evalL2,
    networkL2_simultaneousStep_eq_firstVariation_add_remainder]
  module

/-- The actual simultaneous-step residual update in the exact form consumed
by the fixed-entry-filter recurrence. -/
theorem residualL2_populationGradientStep_eq_tangentOperator_add_remainder
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : RealTrigPolynomial)
    (hn : n ≠ 0) (eta : ℝ) :
    residualL2 fixed
        (simultaneousStep parameters (populationGradient fixed parameters target.eval) eta)
        target.continuous_eval =
      residualL2 fixed parameters target.continuous_eval -
        (eta * (n : ℝ)) • normalizedL2TangentOperator fixed parameters
          (residualL2 fixed parameters target.continuous_eval) +
          simultaneousStepNetworkTaylorRemainderL2 fixed parameters
            (populationGradient fixed parameters target.eval) eta := by
  rw [residualL2_populationGradientStep_eq_firstVariation_add_remainder,
    networkFirstVariationL2_populationGradient_eq_width_smul_tangentOperator
      fixed parameters target hn, smul_smul]

end

end MMNNTrain

#print axioms MMNNTrain.residualL2_populationGradientStep_eq_firstVariation_add_remainder
#print axioms MMNNTrain.norm_simultaneousStepNetworkTaylorRemainderL2_le_of_pointwise
#print axioms MMNNTrain.residualL2_populationGradientStep_eq_tangentOperator_add_remainder
