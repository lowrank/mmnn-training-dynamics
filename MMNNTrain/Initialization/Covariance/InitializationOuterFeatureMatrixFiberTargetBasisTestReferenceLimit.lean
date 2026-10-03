import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordReferenceLimit
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePSD
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Source-integral convergence for the diagonal two-target population reference.

The diagonal reference kernel now has a pointwise explicit limit.  Bounded
target representatives supply the domination needed to carry that limit
through the actual two-source population-reference integral.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

namespace RealTrigPolynomial

/-- The two-target population-reference matrix associated with the explicit
diagonal limiting Gaussian-chord kernel. -/
def diagonalTargetBasisTestPopulationReferenceLimit
    (target : RealTrigPolynomial) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ p : ℝ × ℝ,
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      target.centeredTargetL2BasisRepresentative i p.1 *
        target.centeredTargetL2BasisRepresentative j p.2
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

/-- Every entry of the actual diagonal two-target population reference
converges to the corresponding entry of its explicit limiting matrix. -/
theorem tendsto_diagonal_targetBasisTestPopulationReference_apply
    (target : RealTrigPolynomial) (i j : Fin 2) :
    Tendsto (fun t : ℕ ↦
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t i j)
      atTop (𝓝 (diagonalTargetBasisTestPopulationReferenceLimit target i j)) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let D : ℝ := (1 / 2 : ℝ) * C ^ 2
  let ν : Measure ℝ := normalizedIntervalMeasure
  let F : ℕ → ℝ × ℝ → ℝ := fun t p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
      target.centeredTargetL2BasisRepresentative i p.1 *
        target.centeredTargetL2BasisRepresentative j p.2
  let f : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      target.centeredTargetL2BasisRepresentative i p.1 *
        target.centeredTargetL2BasisRepresentative j p.2
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hDint : Integrable (fun _ : ℝ × ℝ ↦ D) (ν.prod ν) := integrable_const _
  have hmeas (t : ℕ) : AEStronglyMeasurable (F t) (ν.prod ν) := by
    dsimp only [F, ν]
    exact (integrable_referenceKernel_targetBasisTestWeighted target t t i j).aestronglyMeasurable
  have hbound (t : ℕ) (p : ℝ × ℝ) : ‖F t p‖ ≤ D := by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg t t p.1 p.2)]
    have hleft : initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
        |target.centeredTargetL2BasisRepresentative i p.1| ≤ (1 / 2 : ℝ) * C := by
      exact mul_le_mul
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half t t p.1 p.2)
        (target.abs_centeredTargetL2BasisRepresentative_le_envelope i p.1)
        (abs_nonneg _) (by norm_num)
    calc
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
          |target.centeredTargetL2BasisRepresentative i p.1| *
            |target.centeredTargetL2BasisRepresentative j p.2| ≤
          ((1 / 2 : ℝ) * C) * C := by
            exact mul_le_mul hleft
              (target.abs_centeredTargetL2BasisRepresentative_le_envelope j p.2)
              (abs_nonneg _) (mul_nonneg (by norm_num) hC)
      _ = D := by
        dsimp only [D]
        ring
  have hlim (p : ℝ × ℝ) : Tendsto (fun t : ℕ ↦ F t p) atTop (𝓝 (f p)) := by
    dsimp only [F, f]
    exact ((tendsto_diagonalGaussianChordReferenceKernel p.1 p.2).mul_const
      (target.centeredTargetL2BasisRepresentative i p.1)).mul_const
        (target.centeredTargetL2BasisRepresentative j p.2)
  have hintegral : Tendsto (fun t : ℕ ↦ ∫ p, F t p ∂ν.prod ν) atTop
      (𝓝 (∫ p, f p ∂ν.prod ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ D) hmeas hDint
    · intro t
      exact Eventually.of_forall fun p ↦ hbound t p
    · exact Eventually.of_forall hlim
  have href (t : ℕ) :
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t i j =
        ∫ p, F t p ∂ν.prod ν := by
    unfold initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
    change (∫ x, ∫ y,
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y *
        target.centeredTargetL2BasisRepresentative i x *
          target.centeredTargetL2BasisRepresentative j y
      ∂ν ∂ν) = _
    exact (integral_prod _ (integrable_referenceKernel_targetBasisTestWeighted target t t i j)).symm
  rw [show (fun t : ℕ ↦
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t i j) =
      fun t ↦ ∫ p, F t p ∂ν.prod ν by
        funext t
        exact href t]
  simpa only [diagonalTargetBasisTestPopulationReferenceLimit, f, ν] using hintegral

/-- The complete diagonal two-target population-reference matrix converges
entrywise, hence in its finite product topology, to the explicit source
integral matrix. -/
theorem tendsto_diagonal_targetBasisTestPopulationReference
    (target : RealTrigPolynomial) :
    Tendsto (fun t : ℕ ↦
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t)
      atTop (𝓝 (diagonalTargetBasisTestPopulationReferenceLimit target)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_diagonal_targetBasisTestPopulationReference_apply target i j

/-- Determinants of the actual diagonal two-target population references
converge to the determinant of the explicit limiting source-integral matrix.
Thus strict positivity of that one limiting determinant is precisely the
remaining reference-positivity input for the diagonal Cauchy calibration. -/
theorem tendsto_diagonal_targetBasisTestPopulationReference_det
    (target : RealTrigPolynomial) :
    Tendsto (fun t : ℕ ↦
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t).det)
      atTop (𝓝 (diagonalTargetBasisTestPopulationReferenceLimit target).det) := by
  exact (continuous_id.matrix_det.tendsto _).comp
    (tendsto_diagonal_targetBasisTestPopulationReference target)

/-- The explicit diagonal source-integral limit is positive semidefinite.
This uses closedness of the finite-dimensional positive-semidefinite cone,
not a new integral-kernel calculation. -/
theorem posSemidef_diagonalTargetBasisTestPopulationReferenceLimit
    (target : RealTrigPolynomial) :
    Matrix.PosSemidef (diagonalTargetBasisTestPopulationReferenceLimit target) := by
  apply Matrix.posSemidef_is_closed.mem_of_tendsto
    (tendsto_diagonal_targetBasisTestPopulationReference target)
  filter_upwards [eventually_ne_atTop 0] with t ht
  exact posSemidef_targetBasisTestPopulationReference ht target

/-- For the limiting two-target reference, the missing strict-kernel argument
is equivalently its nonzero determinant.  Positive semidefiniteness and the
sign of a nonzero determinant are already discharged. -/
theorem posDef_diagonalTargetBasisTestPopulationReferenceLimit_iff_det_ne_zero
    (target : RealTrigPolynomial) :
    Matrix.PosDef (diagonalTargetBasisTestPopulationReferenceLimit target) ↔
      (diagonalTargetBasisTestPopulationReferenceLimit target).det ≠ 0 :=
  (posSemidef_diagonalTargetBasisTestPopulationReferenceLimit target).posDef_iff_det_ne_zero

/-- The explicit limiting determinant is nonnegative before the remaining
strict-positive-definiteness argument. -/
theorem diagonalTargetBasisTestPopulationReferenceLimit_det_nonneg
    (target : RealTrigPolynomial) :
    0 ≤ (diagonalTargetBasisTestPopulationReferenceLimit target).det :=
  (posSemidef_diagonalTargetBasisTestPopulationReferenceLimit target).det_nonneg

end RealTrigPolynomial

end

end MMNNTrain
