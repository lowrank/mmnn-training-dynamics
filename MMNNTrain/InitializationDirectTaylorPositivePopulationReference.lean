import MMNNTrain.InitializationNearIdentityTwoRowTargetBasisTestWitness

/-!
Positive deterministic reference for the direct-Taylor two-target route.

The near-identity witness already proves the exact nondegeneracy theorem for
the bounded target-test population reference.  This module exposes that
result under the direct-Taylor pipeline and supplies a positive floor that
can be passed to determinant-tail interfaces.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Positive centered target energy gives the positive deterministic
two-target population-reference determinant used by direct Taylor. -/
theorem det_directTaylorTargetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (m s : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy) :
    0 < (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target
      (2 + m) (1 + s)).det := by
  exact det_targetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos
    target m s henergy

/-- A positive reference determinant admits an explicit positive floor for
the direct-Taylor determinant lower-tail theorem. -/
theorem exists_pos_le_directTaylorTargetBasisTestPopulationReference_det_floor
    (target : RealTrigPolynomial) (m s : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ d : ℝ, 0 < d ∧
      d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target
        (2 + m) (1 + s)).det := by
  have hdet :=
    det_directTaylorTargetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos
      target m s henergy
  refine ⟨(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target
      (2 + m) (1 + s)).det / 2, ?_, ?_⟩
  · linarith
  · linarith

end RealTrigPolynomial

end

end MMNNTrain
