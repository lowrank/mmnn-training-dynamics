import MMNNTrain.Dynamics.Descent.ActualSimultaneousGDPositiveRidgeFilterRecursion
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Stable positive tangent steps are contractions

The manuscript's Jacobian stability test is the scalar condition
`η ‖J J*‖ ≤ 1` (with slack).  A positive self-adjoint operator satisfies
the stronger general implication `η ‖K‖ ≤ 2 ⟹ ‖I - η K‖ ≤ 1`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A nonnegative step of size at most twice the reciprocal operator norm
contracts every vector for a positive self-adjoint Hilbert operator. -/
theorem positiveSelfAdjoint_step_contract
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hself : IsSelfAdjoint K)
    (hpositive : ∀ v : E, 0 ≤ inner ℝ (K v) v)
    (eta : ℝ) (heta : 0 ≤ eta) (hstep : eta * ‖K‖ ≤ 2)
    (v : E) : ‖v - eta • K v‖ ≤ ‖v‖ := by
  let T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - eta • K
  have hTsym : T.IsSymmetric := by
    change ((ContinuousLinearMap.id ℝ E - eta • K).toLinearMap).IsSymmetric
    have hId : (ContinuousLinearMap.id ℝ E).toLinearMap = LinearMap.id := by
      ext x
      rfl
    simpa only [ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_smul, hId] using
        LinearMap.IsSymmetric.id.sub
          ((hself.isSymmetric).smul (by simp))
  have hquad (u : E) : inner ℝ (K u) u ≤ ‖K‖ * ‖u‖ ^ 2 := by
    calc
      inner ℝ (K u) u ≤ ‖K u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg u)
      _ = ‖K‖ * ‖u‖ ^ 2 := by ring
  have hweighted (u : E) :
      0 ≤ eta * inner ℝ (K u) u ∧
        eta * inner ℝ (K u) u ≤ 2 * ‖u‖ ^ 2 := by
    constructor
    · exact mul_nonneg heta (hpositive u)
    · calc
        eta * inner ℝ (K u) u ≤ eta * (‖K‖ * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad u) heta
        _ = (eta * ‖K‖) * ‖u‖ ^ 2 := by ring
        _ ≤ 2 * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
  have hinner (u : E) :
      inner ℝ (T u) u = ‖u‖ ^ 2 - eta * inner ℝ (K u) u := by
    simp only [T, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hRayleigh (u : E) : |T.rayleighQuotient u| ≤ 1 := by
    by_cases hu : u = 0
    · simp [hu]
    have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    change |inner ℝ (T u) u / ‖u‖ ^ 2| ≤ 1
    apply abs_le.mpr
    constructor
    · apply (le_div_iff₀ hu2).mpr
      rw [hinner]
      have h := (hweighted u).2
      nlinarith
    · apply (div_le_iff₀ hu2).mpr
      rw [hinner]
      have h := (hweighted u).1
      nlinarith
  have hTnorm : ‖T‖ ≤ 1 := by
    rw [T.norm_eq_iSup_rayleighQuotient hTsym]
    exact ciSup_le hRayleigh
  calc
    ‖v - eta • K v‖ = ‖T v‖ := by simp [T]
    _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hTnorm (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- The actual unnormalized population tangent operator is self-adjoint. -/
theorem populationL2TangentOperator_isSelfAdjoint
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    IsSelfAdjoint (populationL2TangentOperator fixed parameters) := by
  unfold populationL2TangentOperator
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  change (((n : ℝ) • normalizedL2TangentOperator fixed parameters).toLinearMap).IsSymmetric
  simpa only [ContinuousLinearMap.toLinearMap_smul] using
    (normalizedL2TangentOperator_isSelfAdjoint fixed parameters).isSymmetric.smul (by simp)

/-- The manuscript step-size test discharges the abstract contraction input
for the actual simultaneous-GD tangent operator. -/
theorem simultaneousGDTangentOperator_step_contract
    {n r : ℕ} (fixed : FixedParameters n r)
    (trajectory : ℕ → TrainableParameters n r) (eta : ℕ → ℝ)
    (hstep : ∀ m, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator fixed trajectory m‖ ≤ 2)
    (m : ℕ) (v : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖v - eta m • simultaneousGDTangentOperator fixed trajectory m v‖ ≤ ‖v‖ := by
  exact positiveSelfAdjoint_step_contract
    (simultaneousGDTangentOperator fixed trajectory m)
    (populationL2TangentOperator_isSelfAdjoint fixed (trajectory m))
    (populationL2TangentOperator_quadratic_nonneg fixed (trajectory m))
    (eta m) (hstep m).1 (hstep m).2 v

/-- The fixed-filter residual bound for actual simultaneous GD under the
scalar Jacobian-stability test, with no abstract contraction premise. -/
theorem simultaneousGD_positiveRidgeLowFilter_residual_bound_of_stepNorm
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (trajectory : ℕ → TrainableParameters n r) (eta : ℕ → ℝ)
    (hn : n ≠ 0)
    (hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient fixed parameters target.eval) eta trajectory)
    {mu : ℝ} (hmu : 0 < mu)
    (hstep : ∀ m, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator fixed trajectory m‖ ≤ 2)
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
  exact simultaneousGD_positiveRidgeLowFilter_residual_bound_of_drift
    fixed target trajectory eta hn hGD hmu
    (simultaneousGDTangentOperator_step_contract fixed trajectory eta hstep) j

end

end MMNNTrain

#print axioms MMNNTrain.positiveSelfAdjoint_step_contract
#print axioms MMNNTrain.simultaneousGDTangentOperator_step_contract
#print axioms MMNNTrain.simultaneousGD_positiveRidgeLowFilter_residual_bound_of_stepNorm
