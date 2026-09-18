import MMNNTrain.InitializationCauchyUniformReferenceCalibration
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceLimit
import MMNNTrain.InitializationUniformSineFeatureDiagonalTargetQuadratic

/-!
The analytic reference-limit handoff for the diagonal Cauchy argument.

The still-open model-specific task is convergence of the diagonal population
reference to a matrix with positive determinant.  This file proves the exact
topological and scalar consequence of that task: one eventually obtains a
fixed positive determinant floor and hence one fixed set of Cauchy/PL
tolerances on the diagonal.  It introduces no convergence hypothesis into a
headline theorem.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

namespace RealTrigPolynomial

/-- Convergence of diagonal target-reference matrices to a matrix with
positive determinant gives an eventual half-determinant floor. -/
theorem eventually_diagonal_targetBasisTestPopulationReference_det_ge_half_of_tendsto
    (target : RealTrigPolynomial) {limit : Matrix (Fin 2) (Fin 2) ℝ}
    (hlimit : 0 < limit.det)
    (hconverges : Tendsto
      (fun t : ℕ ↦ initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target t t) atTop (𝓝 limit)) :
    ∀ᶠ t : ℕ in atTop,
      limit.det / 2 ≤
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target t t).det := by
  have hdet : Tendsto
      (fun t : ℕ ↦ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target t t).det) atTop (𝓝 limit.det) :=
    (continuous_id.matrix_det.tendsto limit).comp hconverges
  exact hdet.eventually (Ioi_mem_nhds (by linarith))

/-- An eventual positive diagonal determinant floor chooses one fixed Cauchy
tolerance and one fixed split reference tolerance for all sufficiently large
diagonal widths. -/
theorem exists_pos_eventually_diagonal_directTaylorActualReferenceRawPL_tailTolerances_of_det_lower
    (target : RealTrigPolynomial) {d : ℝ} (hd : 0 < d)
    (hdet : ∀ᶠ t : ℕ in atTop,
      d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target t t).det) :
    ∃ tolerance epsilon rho : ℝ, 0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      ∀ᶠ t : ℕ in atTop,
        0 < target.directTaylorActualReferenceDeterminantThreshold t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) ∧
        0 < target.directTaylorActualReferenceRawPLCoefficient t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) := by
  obtain ⟨tolerance, epsilon, rho, htolerance, hepsilon, hrho, hpositive⟩ :=
    target.exists_pos_directTaylorActualReferenceRawPL_tailTolerances_of_det_lower_on
      (fun n r ↦ n = r) hd
  refine ⟨tolerance, epsilon, rho, htolerance, hepsilon, hrho, ?_⟩
  filter_upwards [hdet] with t ht
  exact hpositive t t rfl ht

/-- A positive-determinant diagonal reference limit supplies the fixed
tolerances needed before the diagonal mesh/Cauchy tail chooses its width. -/
theorem exists_pos_eventually_diagonal_directTaylorActualReferenceRawPL_tailTolerances_of_tendsto
    (target : RealTrigPolynomial) {limit : Matrix (Fin 2) (Fin 2) ℝ}
    (hlimit : 0 < limit.det)
    (hconverges : Tendsto
      (fun t : ℕ ↦ initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target t t) atTop (𝓝 limit)) :
    ∃ tolerance epsilon rho : ℝ, 0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      ∀ᶠ t : ℕ in atTop,
        0 < target.directTaylorActualReferenceDeterminantThreshold t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) ∧
        0 < target.directTaylorActualReferenceRawPLCoefficient t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) := by
  apply
    exists_pos_eventually_diagonal_directTaylorActualReferenceRawPL_tailTolerances_of_det_lower
    (d := limit.det / 2)
  · linarith
  · exact target.eventually_diagonal_targetBasisTestPopulationReference_det_ge_half_of_tendsto
      hlimit hconverges

/-- The explicit diagonal source-integral limit supplies the same fixed
calibration as soon as its one strict determinant statement is established.
The matrix and determinant convergence are no longer separate analytic
premises. -/
theorem
    exists_pos_eventually_diagonal_directTaylorActualReferenceRawPL_tailTolerances_of_explicit_limit
    (target : RealTrigPolynomial)
    (hlimit : 0 < (diagonalTargetBasisTestPopulationReferenceLimit target).det) :
    ∃ tolerance epsilon rho : ℝ, 0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      ∀ᶠ t : ℕ in atTop,
        0 < target.directTaylorActualReferenceDeterminantThreshold t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) ∧
        0 < target.directTaylorActualReferenceRawPLCoefficient t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) := by
  exact
    exists_pos_eventually_diagonal_directTaylorActualReferenceRawPL_tailTolerances_of_tendsto
    hlimit (tendsto_diagonal_targetBasisTestPopulationReference target)

/-- Positive centered target energy discharges the strict determinant input
for the explicit diagonal reference limit and therefore fixes the diagonal
Cauchy/PL tolerances eventually. -/
theorem
    exists_pos_eventually_diagonal_rawPL_tolerances_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ tolerance epsilon rho : ℝ, 0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      ∀ᶠ t : ℕ in atTop,
        0 < target.directTaylorActualReferenceDeterminantThreshold t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) ∧
        0 < target.directTaylorActualReferenceRawPLCoefficient t t
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target t t).det / 2) tolerance (epsilon + rho) := by
  apply
    exists_pos_eventually_diagonal_directTaylorActualReferenceRawPL_tailTolerances_of_explicit_limit
  exact
    det_diagonalTargetBasisTestPopulationReferenceLimit_pos_of_centeredTargetL2Energy_pos
    target henergy

end RealTrigPolynomial

end

end MMNNTrain
