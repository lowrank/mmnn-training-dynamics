import MMNNTrain.PositiveTangentStepContraction
import MMNNTrain.SimultaneousStepNetworkTaylorQuadraticBound

/-!
# A finite-prefix fixed-filter budget with quadratic Taylor forcing

The literal simultaneous-GD residual recursion has two finite-prefix forcing
sources: moving tangent-operator drift and a quadratic network-output Taylor
term.  The latter is discharged from a segment second-variation envelope.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The fixed rational filter along a finite actual-GD prefix, with the
Taylor remainders replaced by the pointwise Hessian envelope times `η²`. -/
theorem simultaneousGD_positiveRidgeLowFilter_residual_bound_of_quadraticTaylorPrefix
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (trajectory : ℕ → TrainableParameters n r) (eta : ℕ → ℝ)
    (hn : n ≠ 0)
    (hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient fixed parameters target.eval) eta trajectory)
    {mu : ℝ} (hmu : 0 < mu)
    (hstep : ∀ m, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator fixed trajectory m‖ ≤ 2)
    (j : ℕ) (Hf : ℝ) (hHf : 0 ≤ Hf)
    (hsecond : ∀ m < j, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong fixed (trajectory m)
        (populationGradient fixed (trajectory m) target.eval) (-eta m * t) x| ≤
          Hf * trainableNormSq
            (populationGradient fixed (trajectory m) target.eval)) :
    ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
        (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
        (simultaneousGDResidualL2 fixed target trajectory j)‖ ≤
      ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
        (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
        (simultaneousGDResidualL2 fixed target trajectory 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| *
            (2 * ‖simultaneousGDTangentOperator fixed trajectory m -
              simultaneousGDTangentOperator fixed trajectory 0‖ *
                ‖simultaneousGDResidualL2 fixed target trajectory m‖) +
            (Hf * trainableNormSq
              (populationGradient fixed (trajectory m) target.eval)) * eta m ^ 2 / 2) := by
  have hbase := simultaneousGD_positiveRidgeLowFilter_residual_bound_of_stepNorm
    fixed target trajectory eta hn hGD hmu hstep j
  have hTaylor (m : ℕ) (hm : m ∈ Finset.range j) :
      ‖simultaneousGDTaylorRemainderL2 fixed target trajectory eta m‖ ≤
        (Hf * trainableNormSq
          (populationGradient fixed (trajectory m) target.eval)) * eta m ^ 2 / 2 := by
    unfold simultaneousGDTaylorRemainderL2
    exact norm_simultaneousStepNetworkTaylorRemainderL2_le_of_secondVariation
      fixed (trajectory m) (populationGradient fixed (trajectory m) target.eval)
      (eta m) (Hf * trainableNormSq
        (populationGradient fixed (trajectory m) target.eval))
      (mul_nonneg hHf (trainableNormSq_nonneg _))
      (hsecond m (Finset.mem_range.mp hm))
  calc
    _ ≤ ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
          (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
          (simultaneousGDResidualL2 fixed target trajectory 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| *
            (2 * ‖simultaneousGDTangentOperator fixed trajectory m -
              simultaneousGDTangentOperator fixed trajectory 0‖ *
                ‖simultaneousGDResidualL2 fixed target trajectory m‖) +
            ‖simultaneousGDTaylorRemainderL2 fixed target trajectory eta m‖) := hbase
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum
      intro m hm
      exact add_le_add (le_refl _) (hTaylor m hm)

/-- The quadratic Taylor sum reduces to the standard weighted-gradient
energy when every accepted step is at most `2 η∞`. -/
theorem sum_quadraticTaylorPrefix_le_weightedGradientEnergy
    (j : ℕ) (eta gradientSq : ℕ → ℝ) (Hf etaInfinity : ℝ)
    (hHf : 0 ≤ Hf)
    (hstep : ∀ m < j, 0 ≤ eta m ∧ eta m ≤ 2 * etaInfinity)
    (hgradient : ∀ m < j, 0 ≤ gradientSq m) :
    (∑ m ∈ Finset.range j, (Hf * gradientSq m) * eta m ^ 2 / 2) ≤
      Hf * etaInfinity *
        (∑ m ∈ Finset.range j, eta m * gradientSq m) := by
  calc
    (∑ m ∈ Finset.range j, (Hf * gradientSq m) * eta m ^ 2 / 2) ≤
        ∑ m ∈ Finset.range j,
          Hf * etaInfinity * (eta m * gradientSq m) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' : m < j := Finset.mem_range.mp hm
      have hsq : eta m ^ 2 ≤ (2 * etaInfinity) * eta m := by
        nlinarith [mul_le_mul_of_nonneg_right (hstep m hm').2 (hstep m hm').1]
      calc
        (Hf * gradientSq m) * eta m ^ 2 / 2 =
            ((Hf * gradientSq m) / 2) * eta m ^ 2 := by ring
        _ ≤ ((Hf * gradientSq m) / 2) * ((2 * etaInfinity) * eta m) :=
          mul_le_mul_of_nonneg_left hsq (by
            exact div_nonneg (mul_nonneg hHf (hgradient m hm')) (by norm_num))
        _ = Hf * etaInfinity * (eta m * gradientSq m) := by ring
    _ = Hf * etaInfinity *
          (∑ m ∈ Finset.range j, eta m * gradientSq m) := by rw [Finset.mul_sum]

end

end MMNNTrain

#print axioms MMNNTrain.simultaneousGD_positiveRidgeLowFilter_residual_bound_of_quadraticTaylorPrefix
#print axioms MMNNTrain.sum_quadraticTaylorPrefix_le_weightedGradientEnergy
