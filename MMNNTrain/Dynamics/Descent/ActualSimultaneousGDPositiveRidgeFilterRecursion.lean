import MMNNTrain.Dynamics.Descent.SimultaneousStepResidualL2TaylorIdentity
import MMNNTrain.Model.Operators.PositiveRidgeLowFilterContraction

/-!
# Fixed rational entry filter along actual simultaneous gradient descent

This connects the exact four-block population-gradient trajectory to the
abstract fixed-filter residual recurrence.  Operator stability remains an
explicit deterministic input.  The Taylor term is the literal nonlinear
output remainder of each accepted simultaneous step.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The unnormalized population tangent operator `J J*`. -/
def populationL2TangentOperator {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (n : ℝ) • normalizedL2TangentOperator fixed parameters

/-- Positivity of the actual unnormalized tangent operator. -/
theorem populationL2TangentOperator_quadratic_nonneg
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    0 ≤ inner ℝ (populationL2TangentOperator fixed parameters f) f := by
  rw [populationL2TangentOperator, smul_apply, real_inner_smul_left]
  exact mul_nonneg (Nat.cast_nonneg n)
    (normalizedL2TangentOperator_quadratic_nonneg fixed parameters f)

/-- The actual residual sequence in normalized source `L²`. -/
def simultaneousGDResidualL2 {n r : ℕ} (fixed : FixedParameters n r)
    (target : RealTrigPolynomial) (trajectory : ℕ → TrainableParameters n r) (m : ℕ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  residualL2 fixed (trajectory m) target.continuous_eval

/-- The moving unnormalized tangent operator of the actual trajectory. -/
def simultaneousGDTangentOperator {n r : ℕ} (fixed : FixedParameters n r)
    (trajectory : ℕ → TrainableParameters n r) (m : ℕ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  populationL2TangentOperator fixed (trajectory m)

/-- The literal nonlinear output remainder at one actual GD step. -/
def simultaneousGDTaylorRemainderL2 {n r : ℕ} (fixed : FixedParameters n r)
    (target : RealTrigPolynomial) (trajectory : ℕ → TrainableParameters n r)
    (eta : ℕ → ℝ) (m : ℕ) : Lp ℝ 2 normalizedIntervalMeasure :=
  simultaneousStepNetworkTaylorRemainderL2 fixed (trajectory m)
    (populationGradient fixed (trajectory m) target.eval) (eta m)

/-- The actual simultaneous-GD trajectory satisfies the exact tangent
operator residual update; no linearization error is dropped. -/
theorem simultaneousGDResidualL2_update
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (trajectory : ℕ → TrainableParameters n r) (eta : ℕ → ℝ)
    (hn : n ≠ 0)
    (hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient fixed parameters target.eval) eta trajectory)
    (m : ℕ) :
    simultaneousGDResidualL2 fixed target trajectory (m + 1) =
      simultaneousGDResidualL2 fixed target trajectory m -
        eta m • simultaneousGDTangentOperator fixed trajectory m
          (simultaneousGDResidualL2 fixed target trajectory m) +
        simultaneousGDTaylorRemainderL2 fixed target trajectory eta m := by
  rw [simultaneousGDResidualL2, hGD m]
  rw [residualL2_populationGradientStep_eq_tangentOperator_add_remainder
    fixed (trajectory m) target hn (eta m)]
  simp only [simultaneousGDResidualL2, simultaneousGDTangentOperator,
    populationL2TangentOperator, simultaneousGDTaylorRemainderL2,
    smul_apply, smul_smul]

/-- The fixed rational entry filter bounds the actual residual along a
finite simultaneous-GD trajectory by entry size, moving-kernel forcing,
and the named nonlinear Taylor remainders. -/
theorem simultaneousGD_positiveRidgeLowFilter_residual_bound_of_drift
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (trajectory : ℕ → TrainableParameters n r) (eta : ℕ → ℝ)
    (hn : n ≠ 0)
    (hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient fixed parameters target.eval) eta trajectory)
    {mu : ℝ} (hmu : 0 < mu)
    (hcontract : ∀ m (v : Lp ℝ 2 normalizedIntervalMeasure),
      ‖v - eta m • simultaneousGDTangentOperator fixed trajectory m v‖ ≤ ‖v‖)
    (j : ℕ) :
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
            ‖simultaneousGDTaylorRemainderL2 fixed target trajectory eta m‖) := by
  exact positiveRidgeLowFilter_residual_bound_of_drift
    (simultaneousGDTangentOperator fixed trajectory)
    (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
    (simultaneousGDResidualL2 fixed target trajectory)
    (simultaneousGDTaylorRemainderL2 fixed target trajectory eta) eta
    (simultaneousGDResidualL2_update fixed target trajectory eta hn hGD) hcontract j

end

end MMNNTrain

#print axioms MMNNTrain.simultaneousGDResidualL2_update
#print axioms MMNNTrain.simultaneousGD_positiveRidgeLowFilter_residual_bound_of_drift
