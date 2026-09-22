import MMNNTrain.InitializationDirectTaylorRawDeterminantEntrywiseTail
import MMNNTrain.InitializationDirectTaylorPositivePopulationReference

/-!
The nonconstant target branch supplies the deterministic reference for the raw
direct-Taylor determinant ledger.  The remaining input is only the four
entrywise concentration bounds around that reference.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Positive centered target energy fixes the population reference and its
positive half-determinant floor in the raw two-by-two determinant tail. -/
theorem exists_pos_measureReal_directTaylorCompressionTargetGramDetLowerEvent_compl_le_four_mul_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (m s M : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy) {epsilon c : ℝ}
    (htail : ∀ i j,
      ((initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s))).real
        {e | epsilon <
          |target.directTaylorCompressionTargetGram e M i j -
            initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target (2 + m) (1 + s) i j|} ≤ c) :
    ∃ d : ℝ, 0 < d ∧
      ((initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s))).real
        (target.directTaylorCompressionTargetGramDetLowerEvent M
          (d -
            (|initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s) 0 0| * epsilon +
              |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s) 1 1| * epsilon + epsilon * epsilon +
              |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s) 0 1| * epsilon +
              |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s) 1 0| * epsilon + epsilon * epsilon)))ᶜ ≤
        4 * c := by
  let reference : Matrix (Fin 2) (Fin 2) ℝ :=
    initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target (2 + m) (1 + s)
  have href : 0 < reference.det := by
    dsimp only [reference]
    exact target.det_targetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos
      m s henergy
  refine ⟨reference.det / 2, by linarith, ?_⟩
  have hdet : reference.det / 2 ≤ reference.det := by linarith
  have htail' : ∀ i j,
      ((initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s))).real
        {e | epsilon <
          |target.directTaylorCompressionTargetGram e M i j - reference i j|} ≤ c := by
    simpa only [reference] using htail
  simpa only [reference] using
    target.measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le_four_mul
      M reference hdet htail'

end RealTrigPolynomial

end

end MMNNTrain
