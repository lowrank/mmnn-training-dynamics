import MMNNTrain.Dynamics.Descent.PositiveTangentStepContraction
import MMNNTrain.Dynamics.Descent.SimultaneousStepNetworkTaylorQuadraticBound
import MMNNTrain.Model.Operators.PositiveRidgeActualMovingPL
import MMNNTrain.Dynamics.Descent.FixedEntryFilterResidualRecursion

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

/-- The manuscript's smooth spectral low filter along the literal
simultaneous-GD trajectory.  This is the exact `lem: Plow e_m` recurrence
specialized to the actual residual update, with the Taylor forcing replaced
by its segment-Hessian envelope. -/
theorem simultaneousGD_smoothSpectralLowFilter_residual_bound_of_quadraticTaylorPrefix
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (trajectory : ℕ → TrainableParameters n r) (eta : ℕ → ℝ)
    (hn : n ≠ 0)
    (hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient fixed parameters target.eval) eta trajectory)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    {mu : ℝ} (hmu : 0 < mu)
    (j : ℕ)
    (hstep : ∀ m < j, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator fixed trajectory m‖ ≤ 2)
    (Hf : ℝ) (hHf : 0 ≤ Hf)
    (hsecond : ∀ m < j, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong fixed (trajectory m)
        (populationGradient fixed (trajectory m) target.eval) (-eta m * t) x| ≤
          Hf * trainableNormSq
            (populationGradient fixed (trajectory m) target.eval)) :
    ‖normalizedTangentSmoothSpectralLowFilterCLM fixed (trajectory 0) chi mu
        (simultaneousGDResidualL2 fixed target trajectory j)‖ ≤
      ‖normalizedTangentSmoothSpectralLowFilterCLM fixed (trajectory 0) chi mu
        (simultaneousGDResidualL2 fixed target trajectory 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| *
            (2 * ‖simultaneousGDTangentOperator fixed trajectory m -
              simultaneousGDTangentOperator fixed trajectory 0‖ *
                ‖simultaneousGDResidualL2 fixed target trajectory m‖) +
            (Hf * trainableNormSq
              (populationGradient fixed (trajectory m) target.eval)) * eta m ^ 2 / 2) := by
  let S := normalizedL2TangentOperator fixed (trajectory 0)
  let K := simultaneousGDTangentOperator fixed trajectory
  let e := simultaneousGDResidualL2 fixed target trajectory
  let remainder := simultaneousGDTaylorRemainderL2 fixed target trajectory eta
  let U := l2TangentCoordinateSpan fixed (trajectory 0)
  letI : FiniteDimensional ℝ U := by
    unfold U l2TangentCoordinateSpan
    exact FiniteDimensional.span_of_finite ℝ
      (Set.finite_range (tangentCoordinateFeatureL2 fixed (trajectory 0)))
  have hrange : S.toLinearMap.range ≤ U := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact normalizedL2TangentOperator_mem_l2TangentCoordinateSpan fixed (trajectory 0) x
  letI : FiniteDimensional ℝ S.toLinearMap.range :=
    Submodule.finiteDimensional_of_le hrange
  let P := normalizedTangentSmoothSpectralLowFilterCLM fixed (trajectory 0) chi mu
  have hP_apply (v : Lp ℝ 2 normalizedIntervalMeasure) :
      P v = finiteRangeSmoothSpectralMultiplierCLM S
        (normalizedL2TangentOperator_isSelfAdjoint fixed (trajectory 0)) chi mu v := by
    rfl
  have hpositiveS : ∀ v : Lp ℝ 2 normalizedIntervalMeasure,
      0 ≤ inner ℝ (S v) v := by
    intro v
    simpa only [S] using
      normalizedL2TangentOperator_quadratic_nonneg fixed (trajectory 0) v
  have hentryScale : K 0 = (n : ℝ) • S := by
    simp only [K, S, simultaneousGDTangentOperator, populationL2TangentOperator]
  have hupdate : ∀ m < j,
      e (m + 1) = e m - eta m • K m (e m) + remainder m := by
    intro m hm
    simpa only [e, K, remainder] using
      simultaneousGDResidualL2_update fixed target trajectory eta hn hGD m
  have hcontract : ∀ m < j, ∀ v : Lp ℝ 2 normalizedIntervalMeasure,
      ‖v - eta m • K m v‖ ≤ ‖v‖ := by
    intro m hm v
    exact positiveSelfAdjoint_step_contract
      (K m)
      (populationL2TangentOperator_isSelfAdjoint fixed (trajectory m))
      (populationL2TangentOperator_quadratic_nonneg fixed (trajectory m))
      (eta m) (hstep m hm).1 (hstep m hm).2 v
  have hchiZero : chi 0 = 1 := by
    exact hcut.one_below_one 0 (by norm_num) (by norm_num)
  have hbase := finiteRangeSmoothSpectralMultiplier_residual_bound_of_drift_prefix
    S (normalizedL2TangentOperator_isSelfAdjoint fixed (trajectory 0)) hpositiveS
    chi hchiZero hcut.bounded hmu (n : ℝ) K hentryScale e remainder eta j
    hupdate hcontract
  have hbaseP :
      ‖P (e j)‖ ≤ ‖P (e 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖) := by
    simpa only [P, hP_apply] using hbase
  have hTaylor (m : ℕ) (hm : m ∈ Finset.range j) :
      ‖remainder m‖ ≤
        (Hf * trainableNormSq
          (populationGradient fixed (trajectory m) target.eval)) * eta m ^ 2 / 2 := by
    unfold remainder simultaneousGDTaylorRemainderL2
    exact norm_simultaneousStepNetworkTaylorRemainderL2_le_of_secondVariation
      fixed (trajectory m) (populationGradient fixed (trajectory m) target.eval)
      (eta m) (Hf * trainableNormSq
        (populationGradient fixed (trajectory m) target.eval))
      (mul_nonneg hHf (trainableNormSq_nonneg _))
      (hsecond m (Finset.mem_range.mp hm))
  simpa only [P, e, K] using
    calc
      ‖P (e j)‖ ≤ ‖P (e 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖) := hbaseP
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
#print axioms MMNNTrain.simultaneousGD_smoothSpectralLowFilter_residual_bound_of_quadraticTaylorPrefix
#print axioms MMNNTrain.sum_quadraticTaylorPrefix_le_weightedGradientEnergy
