import MMNNTrain.InitializationDirectTaylorPositiveReferenceTail
import MMNNTrain.InitializationDirectTaylorTargetBasisTestReferenceTransfer

/-!
The positive-reference direct-Taylor determinant tail with its finite
comparison cap already selected.

This is a bookkeeping wrapper only: positive centered target energy supplies
the half-determinant floor, while the compiled finite sum supplies the four
entrywise factorial comparison cap.  The analytic probability charges remain
explicit.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The three explicit failure charges in the direct-Taylor transfer from the
raw Gram to the bounded target-test population reference. -/
def directTaylorTargetBasisTestReferenceTransferFailure
    (target : RealTrigPolynomial) (n r N : ℕ)
    (profileEpsilon deviation tau epsilon W H : ℝ) : ℝ :=
  (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
    (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
    (∑ _i : Fin r, ∑ _j : Fin n,
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))))) +
    (∑ _k : Fin n, ∑ _i : Fin r,
      2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      (8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
        (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))))

/-- Positive centered target energy selects the half-reference-determinant
floor and the canonical finite direct-Taylor comparison cap. -/
theorem measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le_cap_of_centeredTargetL2Energy_pos
    (m s M N : ℕ) (k : Fin (2 + m)) (hN : 0 < N)
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy)
    (profileEpsilon deviation tau epsilon rho : ℝ)
    {W H : ℝ} (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
          (2 + m) (1 + s) x y)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        (2 + m) (1 + s) N tau) ≤ rho)
    (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    (initializationProbabilitySpace (2 + m) (1 + s) :
      Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
      (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target (2 + m) (1 + s)).det / 2 - finiteTwoDeterminantEntrywiseLoss
            (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target (2 + m) (1 + s))
            (target.directTaylorTargetBasisTestActualErrorCap (n := 2 + m) (r := 1 + s) M W H +
              (epsilon + rho))))ᶜ ≤
      target.directTaylorTargetBasisTestReferenceTransferFailure (2 + m) (1 + s) N
        profileEpsilon deviation tau epsilon W H := by
  have hreference : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det :=
    target.det_directTaylorTargetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos
      m s henergy
  simpa only [directTaylorTargetBasisTestReferenceTransferFailure] using
    measureReal_initializationDirectTaylorCompressionTargetGramDetLowerEvent_compl_le_cap
      k (by omega) (by omega) hN target profileEpsilon deviation tau epsilon rho
      hprofileEpsilon hdeviation
      hdeviation_lt_reference hbudget htau hepsilon hW hH (by linarith)

end RealTrigPolynomial

end

end MMNNTrain
